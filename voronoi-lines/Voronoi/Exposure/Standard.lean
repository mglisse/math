import Voronoi.Exposure.Geometry
import Voronoi.Exposure.Motion
import Voronoi.Exposure.Angles
import Voronoi.AngularScale.Angles
import Voronoi.LinearSlice.Motion

/-!
# The analytic tests for both kinds of sample
-/

namespace Voronoi.Exposure

open Short
noncomputable section

theorem geometry (χ : Option ℕ) : Geometry χ := by
  cases χ <;> infer_instance

theorem motions : ∀ χ, Nonempty (Motion χ)
  | none => LinearSlice.motion
  | some d => Flow.motion d

theorem orientations : ∀ χ, Nonempty (Angles χ)
  | none => AngularScale.angles
  | some d => angles d

end
end Voronoi.Exposure
