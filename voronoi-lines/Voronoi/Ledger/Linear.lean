import Voronoi.Ledger.Sums

/-!
# Dependence on one earlier cost
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

/-- The factor on the old cost W is polynomial in B. -/
def Linear (B W f : X → ℕ) : Prop :=
  ∃ g, Poly B g ∧ ∀ x, f x ≤ g x * (W x+1)

theorem Poly.linear (a : Poly B f) : Linear B W f :=
  ⟨f,a,fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem Linear.var : Linear B W W :=
  ⟨_,Poly.const 1,fun x => by rw [one_mul]; exact Nat.le_succ _⟩

theorem Linear.const (k : ℕ) : Linear B W (fun _ => k) := (Poly.const _).linear

theorem Linear.mono (a : Linear B W f) (p : ∀ x, g x ≤ f x) : Linear B W g := by
  obtain ⟨h,q,s⟩ := a
  exact ⟨h,q,fun x => (p x).trans (s x)⟩

theorem Linear.add (a : Linear B W f) (b : Linear B W g) :
    Linear B W (fun x => f x + g x) := by
  obtain ⟨u,i,p⟩ := a
  obtain ⟨v,j,q⟩ := b
  exact ⟨_,i.add j,fun x => by rw [add_mul]; exact Nat.add_le_add (p x) (q x)⟩

theorem Linear.mul (a : Linear B W f) (b : Poly B g) :
    Linear B W (fun x => f x * g x) := by
  obtain ⟨u,i,p⟩ := a
  exact ⟨_,i.mul b,fun x => by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (p x)⟩

theorem Linear.left (a : Linear B W f) (b : Poly B g) :
    Linear B W (fun x => g x * f x) :=
  (a.mul b).mono fun _ => (Nat.mul_comm ..).le

theorem Linear.direct (a : Linear B W f) (b : Poly B W) : Poly B f := by
  obtain ⟨_,p,q⟩ := a
  exact (p.mul (b.add (.const 1))).mono q

theorem Linear.power (a : Linear B W f) : ∃ k : ℕ, ∀ x, f x ≤ (B x+2)^k * (W x+1) := by
  obtain ⟨_,⟨k,p⟩,q⟩ := a
  exact ⟨k,fun x => (q x).trans (Nat.mul_le_mul_right _ (p x))⟩

end
end Voronoi.Ledger
