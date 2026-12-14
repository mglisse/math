import Voronoi.Width.Cost
import Voronoi.AngularScale.Angles
import Voronoi.LinearSlice.Motion

/-!
# Bounds sensitive to the range of contact diameters
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

/-- An arbitrary subset of exact triples or quartets. The two labels left
after k deletions are the pair used for the count. -/
theorem one_interval {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ (D : ℝ), 0 < D → ∀ A : Finset (Finset α), (∀ i ∈ A, InBand L k D i) →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^ε := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  exact pairs V P pos

/-- Only pairs which occur together in the same interval are charged. -/
theorem intervals {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ B : Finset ℝ, (∀ D ∈ B, 0 < D) →
    ∀ A : Finset (Finset α), (∀ i ∈ A, ∃ D ∈ B, InBand L k D i) →
      (A.card:ℝ) ≤ C * (∑ D ∈ B, ((support (A.filter (InBand L k D))).card:ℝ)) *
        (1+Real.log (Fintype.card α:ℝ))^ε := by
  obtain ⟨C,p,bound⟩ := one_interval pos
  refine ⟨C,p,?_⟩
  intro α _ _ n L sk k pk cap B pB A m
  let f := fun D => A.filter (InBand L k D)
  have sub : A ⊆ B.biUnion f := by
    intro i hi
    obtain ⟨D,h,e⟩ := m i hi
    exact mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨hi,e⟩⟩
  have t := (card_le_card sub).trans card_biUnion_le
  have u : (A.card:ℝ) ≤ ∑ D ∈ B, ((f D).card:ℝ) := by exact_mod_cast t
  rw [mul_sum,sum_mul]
  exact u.trans (sum_le_sum fun D h =>
    bound n L sk k pk cap D (pB D h) (f D) (fun _ x => (mem_filter.mp x).2))

end
end Voronoi.Width
