import Voronoi.TipView.Choice

/-!
# A controlled change of pole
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

theorem angle (high : 8 ≤ G) :
    ‖normalAt T i e-N‖*S.r (T.X i e) ≤ 2*K*S.d (T.X i e) := by
  have t := (p.size w.mem w.lt).2
  change ‖normalAt T i e-normalAt T l e‖*S.r (T.X i e) ≤ _ at t
  linarith only [w.slow,t,mul_le_mul_of_nonneg_right high
    (mul_nonneg (norm_nonneg (normalAt T l e-N)) (p.radius w.mem i).le),
    mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub
      (normalAt T i e) (normalAt T l e) N) (p.radius w.mem i).le]

theorem center : (S.inUnits O one_pos).X (T.X i e) =
    contact T i e false-O+S.r (T.X i e) • normalAt T i e := by
  change Site.moved O 1 (S.X _) = S.Q _ (T.l e).1-O+_
  rw [Site.moved,inv_one,one_smul,normalAt,residual (p.outer _ w.mem i).mem]
  abel

theorem follows (high : 8 ≤ G) (px : 0 < ξ) (small : ξ ≤ 1/4) (bound : 16*loss K*K ≤ ξ*G) :
    Tracks ((S.inUnits O one_pos).W N (T.X i e)) (tip T l i e) (S.r (T.X i e)) ξ :=
  tracks w.unit (p.unit w.mem i) (p.radius w.mem i) p.pk p.pg
    (p.positive w.mem w.lt) px small w.center
    (p.tall _ (p.outer _ w.mem i).mem) (p.size w.mem w.lt).1 w.close w.slow (w.angle high) bound

end Choice

end
end Voronoi.TipView
