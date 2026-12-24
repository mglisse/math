import Voronoi.Agreement.Synchronized
import Voronoi.Rate.Growth

/-!
# Polynomial losses after a fixed number of binary logarithms
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

open Rate

/-- Bounded by a polynomial in the r-fold iterated binary length. -/
def Bound (r : ℕ) (f : ℕ → ℕ) :=
  ∃ p, Poly p ∧ ∀ m, f m ≤ p (steps r m)

namespace Bound

variable {f g : ℕ → ℕ}

theorem power_bound (a : Bound r f) : ∃ k, ∀ m, f m ≤ (steps r m+2)^k := by
  obtain ⟨p,⟨k,v⟩,s⟩ := a
  exact ⟨k,fun m => (s m).trans (v _)⟩

theorem mono (a : Bound r f) (s : ∀ m, g m ≤ f m) : Bound r g := by
  obtain ⟨p,z,h⟩ := a
  exact ⟨p,z,fun m => (s m).trans (h m)⟩

theorem const (a : ℕ) : Bound r (fun _ => a) := ⟨_,Poly.const a, fun _ => le_rfl⟩

theorem step (r : ℕ) : Bound r (steps r) := ⟨_,Poly.var,fun _ => le_rfl⟩

theorem var : Bound 0 (fun h => h) := step _

theorem add (a : Bound r f) (b : Bound r g) : Bound r (fun h => f h + g h) := by
  obtain ⟨_,u,x⟩ := a
  obtain ⟨_,v,y⟩ := b
  exact ⟨_,u.add v,fun h => Nat.add_le_add (x h) (y h)⟩

theorem mul (a : Bound r f) (b : Bound r g) : Bound r (fun h => f h * g h) := by
  obtain ⟨_,u,x⟩ := a
  obtain ⟨_,v,y⟩ := b
  exact ⟨_,u.mul v,fun h => Nat.mul_le_mul (x h) (y h)⟩

theorem pow (a : Bound r f) (k : ℕ) : Bound r (fun h => f h ^ k) := by
  obtain ⟨_,u,x⟩ := a
  exact ⟨_,u.pow k,fun h => Nat.pow_le_pow_left (x h) k⟩

theorem log (a : Bound r f) : Bound (r+1) (fun h => bits (f h)) := by
  obtain ⟨k,l⟩ := a.power_bound
  refine ((((step (r+1)).add (const 2)).mul (const k)).add (const 1)).mono ?_
  intro h
  have x := bits_large (steps r h)
  have y : steps r h + 2 ≤ 2^(bits (steps r h)+2) := by rw [pow_add]; omega
  have v := Nat.log_mono_right (b:=2) ((l h).trans (Nat.pow_le_pow_left y k))
  rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)] at v
  rw [steps_succ,Repetition.bits]
  exact Nat.add_le_add_right v 1

theorem comp (a : Bound r f) (b : Bound s g) : Bound (s+r) (fun h => f (g h)) := by
  have sub (j) : Bound (s+j) (fun h => steps j (g h)) := by
    induction j with
    | zero => exact b
    | succ j ih =>
      simpa only [steps_succ,Nat.add_assoc] using ih.log
  obtain ⟨k,h⟩ := a.power_bound
  exact (((sub r).add (const 2)).pow k).mono (fun m => h _)

theorem input (a : Bound r f) (b : Bound 0 g) : Bound r (fun h => f (g h)) := by
  simpa only [Nat.zero_add] using a.comp b

theorem later (a : Bound r f) : Bound (r+1) (fun h => f (bits h)) :=
  ⟨fun q => (q+2)^a.power_bound.choose, (Poly.var.add (Poly.const 2)).pow _,
    fun _ => a.power_bound.choose_spec _⟩

theorem cost_bound (r : ℕ) : Bound r (cost r) :=
  (const _).mul ((step _).add (const _))

theorem cost_height (r : ℕ) : Bound r (fun h => cost (r+1) (2^h)) := by
  have g : Bound 0 (fun h => bits (2^h)) := by
    simp only [Repetition.bits,Nat.log_pow (by decide : 1 < 2)]
    exact var.add (const _)
  exact (const (4^(r+1))).mul (((step r).input g).add (const 1))

theorem sync (k r b : ℕ) : Bound r (fees k (r+1) b) :=
  ((const _).mul (((cost_height r).input
    ((const (2*need (r+1) b)).add ((const 2).mul var))).pow b)).pow k

end Bound

end
end Voronoi.Agreement
