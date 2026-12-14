import Voronoi.AngularScale.Angles
import Voronoi.LinearSlice.Motion
import Voronoi.Short.All
import Voronoi.Short.Diagrams

/-!
# Explicit exponents for the logarithmic factor
-/

namespace Voronoi

theorem Short.budget : Short.Feasible (χ:=none) 2 (fun _ _ => True) := by
  obtain ⟨V⟩ := LinearSlice.motion
  obtain ⟨P⟩ := AngularScale.angles
  exact Short.all_samples V P

/-- Count connected features for arbitrary lines, with an explicit
logarithmic exponent arbitrarily close to two. -/
theorem line_voronoi_log_features {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧
      ((lineDiagram L).ncard : ℝ) ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^((2:ℝ)+ε) := by
  simpa only [Nat.cast_ofNat] using Short.features_bound Short.budget pos

/-- Charge also every minimizing-line membership and every ordered
closure incidence, at the cost of one further logarithm. -/
theorem line_voronoi_log_incidences {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^((3:ℝ)+ε) := by
  simpa only [show (2+1:ℕ) = 3 from rfl,Nat.cast_ofNat] using Short.combined_bound Short.budget pos

end Voronoi
