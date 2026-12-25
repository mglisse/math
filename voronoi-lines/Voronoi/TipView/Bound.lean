import Voronoi.TipView.Local

/-!
# A common threshold for the local estimates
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

structure Enough (K G δ ξ B : ℝ) : Prop where
  big : 8 ≤ G
  tall : 2*(2*K+202) ≤ G
  close : 5 ≤ δ*G
  aim : 16*loss K*K ≤ ξ*G
  far : 4*K^2*B < G

theorem enough (K B : ℝ) (pd : 0 < δ) (px : 0 < ξ) :
    ∃ H, ∀ {G}, H ≤ G → Enough K G δ ξ B := by
  refine ⟨max 8 (max (2*(2*K+202)) (max (5/δ) (max (16*loss K*K/ξ) (4*K^2*B+1)))),?_⟩
  intro G h
  simp only [max_le_iff] at h
  exact ⟨h.1,h.2.1,(div_le_iff₀' pd).mp h.2.2.1,(div_le_iff₀' px).mp h.2.2.2.1,
    by linarith only [h.2.2.2.2]⟩

namespace Choice
variable {p : Fan T V E L Y K G} (w : Choice p e i l O N)
include w

theorem localized (h : Enough K G δ ξ B) (u : r ∈ T.X i e) :
    Localized N ((S.inUnits O one_pos).X (T.X i e)) ((S.inUnits O one_pos).L r)
      ((S.inUnits O one_pos).d (T.X i e)) ((S.inUnits O one_pos).r (T.X i e)) (2*K+403) := by
  change Localized _ _ _ (S.d _ / 1) (S.r _ / 1) _
  rw [div_one,div_one]
  refine Grouping.localized w.unit (p.radius w.mem i) (w.feet u) (w.offset u h.big) ?_ p.pk.le
  linarith only [mul_le_mul_of_nonneg_right h.tall (p.diam w.mem i).le,
    p.tall _ (p.outer _ w.mem i).mem]

end Choice

end
end Voronoi.TipView
