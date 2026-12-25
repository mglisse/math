import Voronoi.TipRows.Both
import Voronoi.RadialKeys.Clock

/-!
# A two-mark condition at a pinned contact
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

/-- At sufficiently close contacts of the same color and very different
assigned scales, the smaller scale is the actual diameter. The angle
between their normals has order d/r for that smaller mark. -/
def Law (S : Sample R3 (some d)) (w : Finset S.label → ℝ) (tag : Breadth.Keys S q)
    (η K : ℝ) :=
  ∀ I ∈ S.M, ∀ r ∈ I, ∀ I' ∈ S.M, ∀ r' ∈ I', tag I r = tag I' r' →
    ‖S.Q I' r'-S.Q I r‖ ≤ η*w I → 16384*w I < η*w I' →
      S.d I = w I ∧ S.d I/S.r I ≤ K*‖normal S I r-normal S I' r'‖ ∧
        ‖normal S I r-normal S I' r'‖ ≤ K*(S.d I/S.r I)

def factor (C : ℝ) := max 4000 (2*C)

theorem big (C : ℝ) : 100 ≤ factor C :=
  le_trans (by norm_num : (100:ℝ) ≤ 4000) (le_max_left ..)

end
end Voronoi.PinnedScale
