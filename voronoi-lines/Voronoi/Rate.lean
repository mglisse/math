import Voronoi.Rate.FamilyCosts
import Voronoi.Rate.Optimize

/-!
# A quantitative upper bound for nearest-line diagrams in Euclidean three-space
-/

namespace Voronoi

/-- Count all connected features, minimizing-line memberships and ordered
closure incidences, for every nonempty finite set of affine lines.
The factor above the square is bounded by the exponential of a fixed
sublinear power of the logarithm. -/
theorem line_voronoi_rate :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        (L.card:ℝ)^2 * Real.exp (C * (1 + Real.log (L.card:ℝ))^(1-c)) := by
  obtain ⟨A,a,b⟩ := Rate.family_rate
  obtain ⟨C,c,pc,pos,small,f⟩ := Rate.balance a 36 (by norm_num)
  refine ⟨C,c,pc,pos,small,?_⟩
  intro L ne h
  have n : (1:ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.mpr ne
  obtain ⟨q,pq,s⟩ := f _ n
  obtain ⟨fd,fm,fi,t⟩ := b q pq L ne h
  exact ⟨fd,fm,fi,t.trans (mul_le_mul_of_nonneg_left s (sq_nonneg _))⟩

end Voronoi
