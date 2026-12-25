import Voronoi.TipView.Error

/-!
# A common origin and pole for a small group of pairs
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

structure Choice (_p : Fan T V E L Y K G) (e : Z) (i l : Fin n) (O N : R3) : Prop where
  mem : e ∈ E
  lt : i < l
  unit : ‖N‖ = 1
  shift : G*‖Y e-O‖ ≤ 4*S.d (T.X i e)
  pole : G*‖normalAt T l e-N‖ ≤ 8*K*slope T i e

theorem choose (p : Fan T V E L Y K G) (s : Walk V E e 4 x) (early : 4 ≤ i.val)
    (late : i.val+4 < l.val) : Choice p e i l (Y x) (normalAt T l x) := by
  refine ⟨s.root,by omega,p.unit s.last l,?_,?_⟩
  · simpa only [Nat.cast_ofNat] using p.walk_origin s early
  have t := p.walk_poles s late
  norm_num at t
  exact t

namespace Choice
variable {p : Fan T V E L Y K G} (w : Choice p e i l O N)
include w

theorem close : G*‖contact T i e false-O‖ ≤ 5*S.d (T.X i e) := by
  linarith only [p.pin _ w.mem i i,w.shift,
    mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
      (contact T i e false) (Y e) O) p.pg.le]

theorem slow :
    G*‖normalAt T l e-N‖*S.r (T.X i e) ≤ 8*K*S.d (T.X i e) := by
  have t := mul_le_mul_of_nonneg_right w.pole (p.radius w.mem i).le
  rwa [mul_assoc (8*K),p.slope_r w.mem i] at t

end Choice

end
end Voronoi.TipView
