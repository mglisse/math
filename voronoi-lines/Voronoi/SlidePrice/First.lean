import Voronoi.SlidePrice.Fixed

/-!
# Fixed horizontal orientation, changing order along each star
-/

namespace Voronoi.SlidePrice

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars Compression
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α} {B : ℕ}

variable [Fintype ι] [LinearOrder ι]
variable [Fintype α]

theorem first (s : Sweep E Y p t (11*r+1) l) (d₀ : F ⊆ E) (q : Up F I Y)
    (m : oneSide r l < I.card) (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt ends F (orders (Fintype.card ι) r) := by
  refine AffineStars.freeze s d₀ (card_le_univ I) m (cost_pos _ _) ?_
  intro S w J v y V P g j
  exact fixed s (w.trans d₀) (fun _ x _ u => q _ (w x) _ (v u)) g j y h₀

end
end Voronoi.SlidePrice
