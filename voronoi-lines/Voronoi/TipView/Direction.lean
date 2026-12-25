import Voronoi.TipView.Vector

/-!
# The direction code can be chosen before the projection
-/

namespace Voronoi.TipView

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X X₀ N₀ : R3}

namespace Tracks
variable (p : Tracks X X₀ R ξ)
include p

theorem direction : ‖Frame.direction X-Frame.direction X₀‖ ≤ ξ/4 := by
  have t := NearFoot.normalized (Frame.dir_unit p.step) p.nonzero (mul_pos p.positive p.step).le
  rw [mul_smul,← Frame.dir_eq p.step] at t
  refine le_of_mul_le_mul_left ?_ p.nonzero
  linarith only [t,mul_le_mul_of_nonneg_left p.size.1 p.pos.le,p.bound]

theorem near (u : ‖Frame.direction X₀-U‖ ≤ ξ/4) : ‖Frame.direction X-U‖ ≤ ξ/2 := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub (Frame.direction X)
    (Frame.direction X₀) U,p.direction,u]

end Tracks

end
end Voronoi.TipView
