import Voronoi.Sharp
import Voronoi.Exposure.Payment
import Voronoi.Exposure.Angles
import Voronoi.Exposure.Geometry
import Voronoi.Exposure.Motion

/-!
# Counting incidences with the same logarithmic exponent as features
-/

namespace Voronoi

/-- The counting argument still applies if each test set has boundedly
many exceptional centers. The bound can depend on the size of that set. -/
theorem Exposure.tested_budget (d : ℕ) :
    Short.Feasible (χ:=some d) 2 (fun _ _ => True) := by
  obtain ⟨V⟩ := Exposure.Flow.motion d
  obtain ⟨P⟩ := Exposure.angles d
  exact Short.all_samples V P

/-- Count connected features, minimizing-line memberships and ordered
closure incidences of the nearest-line diagram, including arbitrary ties. -/
theorem line_voronoi_log_total {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1 + Real.log (L.card:ℝ))^((2:ℝ)+ε) := by
  simpa only [Nat.cast_ofNat] using
    Exposure.combined Short.budget (Exposure.tested_budget Germ.limit) pos

end Voronoi
