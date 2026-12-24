import Voronoi.Ledger.Bits

/-!
# Polynomial growth relative to a varying parameter
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

def Poly (B f : X → ℕ) : Prop := ∃ k : ℕ, ∀ x, f x ≤ (B x+2)^k

theorem Poly.mono (a : Poly B f) (p : ∀ x, g x ≤ f x) : Poly B g := by
  obtain ⟨k,h⟩ := a
  exact ⟨k,fun x => (p x).trans (h x)⟩

theorem Poly.const (k : ℕ) : Poly B (fun _ => k) :=
  ⟨k,fun _ => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.var : Poly B B :=
  ⟨1,fun x => by rw [pow_one]; omega⟩

theorem Poly.mul (a : Poly B f) (b : Poly B g) : Poly B (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,l⟩ := b
  exact ⟨k+j,fun x => by rw [pow_add]; exact Nat.mul_le_mul (h x) (l x)⟩

theorem Poly.add (a : Poly B f) (b : Poly B g) : Poly B (fun x => f x + g x) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,l⟩ := b
  refine ⟨max k j + 1,fun x => ?_⟩
  have p := (h x).trans (Nat.pow_le_pow_right (by omega) (le_max_left k j))
  have q := (l x).trans (Nat.pow_le_pow_right (by omega) (le_max_right k j))
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show 2 ≤ B x+2 by omega))
  exact (Nat.add_le_add p q).trans_eq (mul_two _).symm

theorem Poly.pow (a : Poly B f) (k : ℕ) : Poly B (fun x => f x^k) := by
  obtain ⟨j,h⟩ := a
  exact ⟨j*k,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (h x) _⟩

theorem Poly.trans (a : Poly B f) (b : Poly f g) : Poly B g := by
  obtain ⟨j,h⟩ := b
  exact ((a.add (.const 2)).pow j).mono h

theorem Poly.bit (a : Poly B f) : Poly B (fun x => bits (f x)) :=
  (a.add (.const 1)).mono fun x => bit_small (f x)

end
end Voronoi.Ledger
