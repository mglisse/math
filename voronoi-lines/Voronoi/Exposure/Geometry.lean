import Voronoi.Exposure.ChartRule
import Voronoi.Exposure.Comparable
import Voronoi.Exposure.Disparate
import Voronoi.Exposure.Vertical
import Voronoi.Exposure.MixedBand
import Voronoi.Short.Geometry

/-!
# The five local tests for records with bounded exceptions
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Short

instance (d : ℕ) : Geometry (some d) := by
  obtain ⟨_,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨_,_,high⟩ := RealAlgebra.Context.high 0
  obtain ⟨_,_,mix⟩ := RealAlgebra.Context.mixed 0
  exact ⟨fun h => Chart.rule d cuts h,High.stages d Frame.euclidean high,
    fun e => Foot.comparable d cuts e,Slice.disparate d cuts,
    fun a b c e f => Parabolic.stages d Frame.euclidean mix a b c e f⟩

end
end Voronoi.Exposure
