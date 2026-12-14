import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Choosing one distribution against every demand
-/

namespace Voronoi.Balance

open Finset
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

/-- The finite minimax theorem, in the form needed for the order lemma.
For each nonnegative weighting on the rows there is a good column.
Then one mixed column strategy works for all rows at once. -/
theorem minimax (M : β → α → ℝ) (c : ℝ)
    (test : ∀ w : α → ℝ, (∀ a, 0 ≤ w a) →
      ∃ j, (∑ a, w a * M j a) ≤ c * ∑ a, w a) :
    ∃ p ∈ stdSimplex ℝ β, ∀ a, (∑ j, p j * M j a) ≤ c := by
  let L : (β → ℝ) →ₗ[ℝ] (α → ℝ) :=
    ∑ j : β, (LinearMap.proj (R:=ℝ) j).smulRight (M j)
  have ev (p : β → ℝ) : L p = ∑ j, p j • M j := by
    simp [L,LinearMap.sum_apply]
  let C := fun _ : α => c
  by_cases d : Disjoint (Set.Iic C) (L '' stdSimplex ℝ β)
  · obtain ⟨f,u,v,lo,lt,hi⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic _) isClosed_Iic ((convex_stdSimplex ℝ β).linear_image L)
      ((isCompact_stdSimplex β).image L.continuous_of_finiteDimensional) d
    let B : α → α → ℝ := fun a => Pi.single a 1
    let w := fun a => f (B a)
    have less := lo C Set.self_mem_Iic
    have pos (a) : 0 ≤ w a := by
      by_contra! h
      let r := (f C-u) / w a
      have rp : 0 ≤ r := div_nonneg_of_nonpos (by linarith only [less]) h.le
      have m : C - r • B a ≤ C := by
        apply sub_le_self
        intro i
        simp only [B,Pi.zero_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
        split <;> positivity
      have q := lo _ m
      rw [map_sub,map_smul,smul_eq_mul] at q
      have e : r * f (B a) = f C-u := div_mul_cancel₀ _ h.ne
      linarith only [q,e]
    obtain ⟨j,hj⟩ := test w pos
    have pay (x : α → ℝ) : (∑ a, w a * x a) = f x := by
      have eq : ∑ a : α, x a • B a = x := by
        ext i
        simp [B,Finset.sum_apply,Pi.single_apply]
      convert (congrArg f eq) using 1
      simp [w,map_sum,mul_comm]
    have m : M j ∈ L '' stdSimplex ℝ β := by
      refine ⟨Pi.single j 1,⟨fun i => ?_,?_⟩,?_⟩
      · simp only [Pi.single_apply]
        split <;> norm_num
      · simp [Pi.single_apply]
      · simp [ev,Pi.single_apply]
    have H : (∑ a, w a * C a) = c * ∑ a, w a := by rw [Finset.mul_sum]; simp [C,mul_comm]
    rw [← H,pay,pay] at hj
    exact False.elim ((less.trans (lt.trans (hi _ m))).not_ge hj)
  · obtain ⟨_,h,p,mem,rfl⟩ := Set.not_disjoint_iff.mp d
    exact ⟨p,mem,fun a => by simpa [ev,Finset.sum_apply,C] using (show L p ≤ C from h) a⟩

end Voronoi.Balance
