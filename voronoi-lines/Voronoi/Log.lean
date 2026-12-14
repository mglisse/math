import Voronoi.Log.All
import Voronoi.Log.Allowance

/-!
# A polylogarithmic factor for line Voronoi diagrams
-/

namespace Voronoi

/-- Count all connected features, minimizing-line memberships and ordered
closure incidences of any nonempty finite set of lines in Euclidean
three-space. The constants and the power of the logarithm are absolute. -/
theorem line_voronoi_polylog :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^k := by
  obtain ⟨k,bound⟩ := Log.combined Log.all_samples
  have two := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(3+4/Real.log 2)^k,k,by positivity,?_⟩
  intro L ne h
  obtain ⟨fd,fm,fi,t⟩ := bound L ne h
  have n : (1:ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.mpr ne
  have size : (Exponent.Budget.levels L.card:ℝ) + 2 ≤
      (3+4/Real.log 2)*(1+Real.log (L.card:ℝ)) := by
    linarith only [Exponent.Budget.levels_bound (Finset.card_pos.mpr ne),Real.log_nonneg n]
  refine ⟨fd,fm,fi,?_⟩
  calc
    _ ≤ (L.card:ℝ)^2 * ((Exponent.Budget.levels L.card:ℝ)+2)^k := by exact_mod_cast t
    _ ≤ (L.card:ℝ)^2 * ((3+4/Real.log 2)*(1+Real.log (L.card:ℝ)))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size k) (sq_nonneg _)
    _ = _ := by rw [mul_pow]; ring

end Voronoi
