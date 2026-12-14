import Voronoi.Log.ChartRule
import Voronoi.Log.VerticalBand
import Voronoi.Log.MixedBand
import Voronoi.Log.Side
import Voronoi.Exponent.TallDecomposition
import Voronoi.Exponent.MixedDecomposition

/-!
# Five local tests used by the interval count

The order and scale arguments only use the following conclusions.
The default instance is for exact winning sets on skew lines. With
a bound on failed observations the same conclusions can be supplied
independently, without any change in the counting argument.
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest NearFoot

class Geometry (χ : Option ℕ) : Prop where
  chart : ∀ {K : ℝ}, 1 ≤ K → ∃ n l κ, ∀ q, Local.ChartRule R3 q n l K κ χ
  tall : ∀ K : ℝ, ∃ B n l, ∀ {S : Sample R3 χ} {N : R3}, Tall.Band S N K →
    ∀ A : Series S (S.Z N) n B, ∀ u, Sparse univ A.record u l
  comparable : ∀ {η : ℝ}, 0 < η →
    ∃ α₀ θ₀ : ℝ, 0 < α₀ ∧ 0 < θ₀ ∧ ∀ {α θ ζ}, α ≤ α₀ → θ ≤ θ₀ → ζ ≤ 1/2 →
      ∃ n l K, ∀ u, Comparable R3 u n l η α θ ζ K χ
  disparate : ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, ∀ u, Disparate R3 u n l η θ ζ K χ
  mixed : ∀ {C c η : ℝ}, 201 ≤ C → 0 < c → c ≤ 1/100 → 0 < η → η ≤ 1/4 →
    Nonempty (Log.Arc.Family R3 C c η χ)

instance : Geometry none := by
  obtain ⟨_,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨_,_,high⟩ := RealAlgebra.Context.high 0
  obtain ⟨_,_,mix⟩ := RealAlgebra.Context.mixed 0
  exact ⟨fun h => Log.Chart.chart_rule cuts Frame.euclidean h,
    Log.Vertical.stages Frame.euclidean high,
    fun e => Log.Foot.comparable Frame.euclidean cuts e,Log.Flat.side Frame.euclidean cuts,
    fun a b c d e => Log.Arc.stages Frame.euclidean mix a b c d e⟩

end Voronoi.Short
