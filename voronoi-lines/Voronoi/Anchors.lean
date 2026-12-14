import Voronoi.Anchors.All
import Voronoi.Repetition
import Voronoi.Repetition.Pairs

/-!
# One logarithm and a fixed power of the iterated logarithm

The position tree selects a common ball meeting the marked sets
of feet. The actual views from its center need no width grouping.
-/

namespace Voronoi

namespace Anchors

open Exponent Exponent.Count Nearest Short Finset

theorem exact_budget : Feasible (χ:=none) 1 (fun _ _ => True) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  exact all_samples V P

theorem tested_budget (d : ℕ) : Feasible (χ:=some d) 1 (fun _ _ => True) := by
  obtain ⟨V⟩ := Exposure.Flow.motion d
  obtain ⟨P⟩ := Exposure.angles d
  exact all_samples V P

/-- For any subset of exact triples or quartets on skew lines,
charge only the distinct pairs that are actually used. -/
theorem pairs :
    ∃ (C : ℝ) (r : ℕ), 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
    ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    ∀ A : Finset (Finset α), Family L A k →
      (A.card:ℝ) ≤ C * (Exponent.Count.support A).card * (1+Real.log (Fintype.card α:ℝ)) *
        (1+Real.log (1+Real.log (Fintype.card α:ℝ)))^r := by
  obtain ⟨C,r,c,t⟩ := exact_budget.support_loglog
  refine ⟨C,r,c,?_⟩
  intro α _ _ n L sk k pk cap A g
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  simpa only [pow_one] using t n sk pk cap A ⟨U,sub,many,s,trivial⟩

end Anchors

/-- Arbitrary affine lines. Count connected features, minimizing-line
memberships and ordered closure incidences, including the diagonal. -/
theorem line_voronoi_single_log :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ)) *
          (1 + Real.log (1 + Real.log (L.card:ℝ)))^k := by
  simpa only [pow_one] using
    Repetition.diagrams Anchors.exact_budget (Anchors.tested_budget Germ.limit)

end Voronoi
