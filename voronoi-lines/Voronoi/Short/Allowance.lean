import Voronoi.Short.Support
import Voronoi.Arbitrary.Subfamily
import Voronoi.Features.Generic

/-!
# An allowance uniform over all smaller generic inputs
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

open Arbitrary

theorem generic_cost (done : Feasible a (fun _ _ => True)) (pos : 1 ≤ j) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n s : ℕ, 1 ≤ s → levels n ≤ s^j →
      GenericCost n (B*s*(levels n)^a) := by
  obtain ⟨f,p,cost⟩ := support_cost done
  obtain ⟨m,_,count⟩ := feature_factor
  obtain ⟨B,h⟩ := ((((Slow.const 1).add p).add p).mul (Slow.const m)) j pos
  refine ⟨B+1,Nat.succ_pos _,?_⟩
  intro n s ps u α _ hα l L g
  let d := Fintype.card α
  obtain ⟨_,c⟩ := count hα L g
  rw [card_features] at c
  have lev : levels d ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left l 4))
  have b := h _ _ ps (lev.trans u)
  have both := Nat.add_le_add (Nat.add_le_add (le_refl (d^2))
    (exact_cost (f:=fun h => f h*h^a) cost hα L g.skew 1 le_rfl (by decide)))
    (exact_cost (f:=fun h => f h*h^a) cost hα L g.skew 2 (by decide) le_rfl)
  refine c.trans ((Nat.mul_le_mul_right _ both).trans ?_)
  let y := levels d
  have y1 : 1 ≤ y^a := one_le_pow₀ (levels_pos _)
  have extra : d^2 ≤ d^2*y^a := Nat.le_mul_of_pos_right _ y1
  calc
    _ ≤ (d^2*y^a + d^2*(f y*y^a) + d^2*(f y*y^a))*m :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add extra le_rfl) le_rfl)
    _ = (1+f y+f y)*m*y^a*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (b.trans (Nat.mul_le_mul_right _ (Nat.le_succ B)))
        (Nat.pow_le_pow_left lev a))

theorem allowance_pos (b : 1 ≤ k) (p : 1 ≤ s) (a n : ℕ) :
    1 ≤ k*s*(levels n)^a :=
  Nat.mul_pos (Nat.mul_pos b p) (one_le_pow₀ (levels_pos _))

end
end Voronoi.Short
