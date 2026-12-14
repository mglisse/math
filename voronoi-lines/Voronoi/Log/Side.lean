import Voronoi.Log.Wide
import Voronoi.Exponent.SideRule

/-!
# The same six edges suffice for the polylogarithmic bound
-/

namespace Voronoi.Log.Flat

open Exponent Exponent.NearFoot Exponent.Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q D : ℕ}

theorem side [ProperSpace E] (seed : Frame E) (cuts : AnnularCuts E q D) :
    ∃ η ζ θ₀ : ℝ, 0 < η ∧ 0 < ζ ∧ ζ ≤ 1/2 ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ n l K, ∀ u, Disparate E u n l η θ ζ K :=
  side_uniform seed cuts

end Voronoi.Log.Flat
