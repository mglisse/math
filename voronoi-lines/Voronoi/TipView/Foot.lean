import Voronoi.TipView.Center

/-!
# Classifying the two contacts after the change of origin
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

namespace Choice
variable {p : Fan T V E L Y K G} (w : Choice p e i l O N)
include w

theorem pin (h : Enough K G δ ξ B) :
    ‖(S.inUnits O one_pos).Q (T.X i e) (T.l e).1‖ ≤ δ*(S.inUnits O one_pos).d (T.X i e) := by
  rw [S.shift,dist_eq_norm]
  change ‖contact T i e false-O‖ ≤ δ*(S.d _ / 1)
  rw [div_one]
  refine le_of_mul_le_mul_left ?_ p.pg
  linarith only [w.close,mul_le_mul_of_nonneg_right h.close (p.diam w.mem i).le]

theorem huge (h : Enough K G δ ξ B) (small : δ ≤ μ/2) (u : ¬Small T Y e i μ) :
    μ/2*(S.inUnits O one_pos).d (T.X i e) ≤
      ‖(S.inUnits O one_pos).Q (T.X i e) (T.l e).2‖ := by
  have t := norm_sub_le_norm_sub_add_norm_sub (contact T i e true) O (Y e)
  rw [norm_sub_rev O] at t
  have far := lt_of_not_ge u
  change μ*S.d (T.X i e) < ‖contact T i e true-Y e‖ at far
  rw [S.shift,dist_eq_norm]
  change μ/2*(S.d _ / 1) ≤ ‖contact T i e true-O‖
  rw [div_one]
  refine le_of_mul_le_mul_left ?_ p.pg
  have c := h.close.trans (mul_le_mul_of_nonneg_right small p.pg.le)
  linarith only [mul_le_mul_of_nonneg_left t p.pg.le,w.shift,
    mul_le_mul_of_nonneg_left far.le p.pg.le,
    mul_le_mul_of_nonneg_right c (p.diam w.mem i).le,p.diam w.mem i]

end Choice

end
end Voronoi.TipView
