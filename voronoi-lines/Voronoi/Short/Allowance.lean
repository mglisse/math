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

/-- Use any common bound on the auxiliary costs for all smaller sample
sizes. Only the two grouping factors are kept separate. -/
theorem generic_envelope (done : Feasible (χ:=none) a (fun _ _ => True)) :
    ∃ B : ℕ → ℕ, Slow B ∧ ∀ n k : ℕ, (∀ h ≤ levels n, B h ≤ k) →
      GenericCost n (k*(levels n)^a) := by
  obtain ⟨f,p,cost⟩ := support_cost done
  obtain ⟨m,_,count⟩ := feature_factor
  refine ⟨_,(((Slow.const 1).add p).add p).mul (Slow.const m),?_⟩
  intro n k u α _ hα l L g
  let d := Fintype.card α
  obtain ⟨_,c⟩ := count hα L g
  rw [card_features] at c
  have lev : levels d ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left l 4))
  have b := u _ lev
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
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul b (Nat.pow_le_pow_left lev a))

theorem generic_family (done : Feasible (χ:=none) a (fun _ _ => True)) :
    ∃ B : ℕ → ℕ, Rate.Expo B ∧ ∀ j, 1 ≤ j → 1 ≤ B j ∧
      ∀ n s : ℕ, 1 ≤ s → levels n ≤ s^j → GenericCost n (B j*s*(levels n)^a) := by
  obtain ⟨f,h,cost⟩ := generic_envelope done
  obtain ⟨B,e,fam⟩ := h.family
  refine ⟨_,e.add (Rate.Expo.const 1),?_⟩
  intro j pos
  refine ⟨Nat.succ_pos _,?_⟩
  intro n s ps u
  exact cost n _ fun t l => (fam j pos _ s ps (l.trans u)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ (B j)))

theorem generic_cost (done : Feasible (χ:=none) a (fun _ _ => True)) (pos : 1 ≤ j) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n s : ℕ, 1 ≤ s → levels n ≤ s^j →
      GenericCost n (B*s*(levels n)^a) := by
  obtain ⟨_,_,p⟩ := generic_family done
  exact ⟨_,p j pos⟩

theorem allowance_pos (b : 1 ≤ k) (p : 1 ≤ s) (a n : ℕ) :
    1 ≤ k*s*(levels n)^a :=
  Nat.mul_pos (Nat.mul_pos b p) (one_le_pow₀ (levels_pos _))

end
end Voronoi.Short
