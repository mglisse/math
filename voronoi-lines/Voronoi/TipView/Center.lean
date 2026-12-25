import Voronoi.TipView.Bound

/-!
# The radial distance of each center is comparable with its contact diameter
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

theorem radius (h : Enough K G δ ξ B) (px : 0 < ξ) (small : ξ ≤ 1/4) :
    S.d (T.X i e) ≤ 2*K*MixedLists.radius S O N (T.X i e) ∧
    MixedLists.radius S O N (T.X i e) ≤ 2*K*S.d (T.X i e) := by
  obtain ⟨a,b⟩ := (w.follows h.big px small h.aim).size
  obtain ⟨s,t⟩ := p.size w.mem w.lt
  unfold turn at s t
  unfold MixedLists.radius Sample.rad
  constructor
  · linarith only [s,mul_le_mul_of_nonneg_left a p.pk.le]
  linarith only [t,b]

theorem next (w' : Choice p z j l O N) (s : Walk V E e 4 z) (lt : i.val+4 < j.val)
    (h : Enough K G δ ξ B) (px : 0 < ξ) (small : ξ ≤ 1/4) (pb : 0 < B) :
    B*MixedLists.radius S O N (T.X i e) < MixedLists.radius S O N (T.X j z) := by
  apply lt_of_mul_lt_mul_left _ p.pk.le
  linarith only [mul_le_mul_of_nonneg_left (w.radius h px small).2 (mul_pos p.pk pb).le,
    mul_lt_mul_of_pos_right h.far (p.diam w.mem i),p.walk_diam s lt,(w'.radius h px small).1]

end Choice

end
end Voronoi.TipView
