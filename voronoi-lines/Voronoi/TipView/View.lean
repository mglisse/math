import Voronoi.TipView.Foot

/-!
# Meeting the hypotheses of the mixed comparison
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

theorem look (test : MixedBlocks.Test d (2*K+403) (1/(2*K)) (μ/2) δ ξ B b)
    (h : Enough K G δ ξ B) (big : ¬Small T Y e i μ) (dir : ‖heading T l i e-U‖ ≤ ξ/4) :
    MixedLists.Look (S.inUnits O one_pos) (T.X i e) (T.l e).1 (T.l e).2
      N U (2*K+403) (1/(2*K)) (μ/2) δ ξ := by
  refine ⟨fun _ m => w.localized h m,?_,w.pin h,w.huge h test.small big,
    (w.follows h.big test.pos test.tiny h.aim).near dir⟩
  change 1/(2*K)*(S.d _ / 1) ≤ MixedLists.radius S O N (T.X i e)
  rw [div_one,one_div,inv_mul_le_iff₀ (mul_pos (by norm_num) p.pk)]
  exact (w.radius h test.pos test.tiny).1

end Choice

end
end Voronoi.TipView
