import Voronoi.TipView.Angle

/-!
# Localization of all winning lines after translation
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

theorem chord (u : r ∈ T.X i e) :
    ‖S.Q (T.X i e) r-contact T i e false‖ ≤ S.d (T.X i e) := by
  have t := p.outer _ w.mem i
  rw [← dist_eq_norm]
  exact (S.s.mark _ t.mem).spread _ u _ t.left

theorem feet (u : r ∈ T.X i e) :
    ‖(S.inUnits O one_pos).Q (T.X i e) r‖ ≤ 201*S.d (T.X i e) := by
  rw [S.shift,dist_eq_norm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub
    (S.Q (T.X i e) r) (contact T i e false) O,w.chord u,
    le_mul_of_one_le_left (norm_nonneg (contact T i e false-O)) p.large,
    w.close,p.diam w.mem i]

theorem offset (u : r ∈ T.X i e) (high : 8 ≤ G) :
    ‖((S.inUnits O one_pos).L r).residual ((S.inUnits O one_pos).X (T.X i e))-
      S.r (T.X i e) • N‖ ≤ (2*K+1)*S.d (T.X i e) := by
  let R := S.r (T.X i e)
  have a : ((S.inUnits O one_pos).L r).residual ((S.inUnits O one_pos).X (T.X i e)) =
      S.X (T.X i e)-S.Q (T.X i e) r := by
    change ((S.L r).inUnits O 1).residual (Site.moved O 1 _) = _
    rw [Site.inUnits_residual,inv_one,one_smul]
    rfl
  have t : S.X (T.X i e)-S.Q (T.X i e) r-R • N =
      R • (normalAt T i e-N) - (S.Q (T.X i e) r-contact T i e false) := by
    change _ = _ - (S.Q _ r-S.Q _ (T.l e).1)
    unfold R
    rw [smul_sub,normalAt,residual (p.outer _ w.mem i).mem]
    abel
  rw [a,t]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p.radius w.mem i)]
  linarith only [w.angle high,w.chord u]

end Choice

end
end Voronoi.TipView
