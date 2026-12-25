import Voronoi.TipView.View
import Voronoi.LocalLists.Sampling
import Voronoi.SmallTurns.Graph

/-!
# Local agreement for the mixed comparison
-/

namespace Voronoi.TipRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows TipView
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {s : Fin m ↪o Fin n}

theorem agree (test : MixedBlocks.Test d (2*K+403) (1/(2*K)) (μ/2) δ ξ B b)
    (p : PinnedRows.Fan T V E L Y K G) (h : Enough K G δ ξ B) (sub : F ⊆ E)
    (w : LocalLists.Small V F) (s : LocalLists.Spaced t i l)
    (big : ∀ e ∈ F, ∀ j, ¬Small T Y e (t j) μ)
    (dir : ∀ e ∈ F, ∀ j, ‖heading T l (t j) e-U‖ ≤ ξ/4) :
    MixedLists.Agree T F (2*K+403) (1/(2*K)) (μ/2) δ ξ B b := by
  obtain ⟨x,m⟩ := w.used
  have a : ∀ e ∈ F, ∀ j, TipView.Choice p e (t j) l (Y x) (normalAt T l x) := by
    intro e u j
    exact TipView.choose p ((w.near _ u _ m).sub sub) (by have := s.start j; omega) (s.finish j)
  refine ⟨Y x,normalAt T l x,U,t,p.unit (sub m) l,?_,?_⟩
  · intro e u j
    exact (a e u j).look test h (big e u j) (dir e u j)
  intro j j' lt e u z v
  exact (a e u j).next (a z v j') ((w.near e u z v).sub sub) (s.middle lt) h test.pos test.tiny
    (zero_lt_one.trans_le test.rise)

end
end Voronoi.TipRows
