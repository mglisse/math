import Voronoi.SlidePrice.Side

/-!
# Density with independent heights for the edges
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

theorem graph (s : Sweep E Y p t (11*r+1) l) (v : Back E Y (11*r+1) l)
    (j : ∀ e ∈ E, ∀ i, (Y e i).r e.1 ≠ (Y e i).r e.2) (m : need r l ≤ Fintype.card ι)
    (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt ends E (price (Fintype.card ι) r) := by
  refine word (I:=univ) (m:=oneSide r (l+l)) (side Y) (by rwa [card_univ]) ?_
  intro F d I _ y τ w
  rcases sides (fun _ u => j _ (d u)) w with q|q
  · exact first s.twice d q y h₀
  exact first (s.reverse v) d q y h₀

end
end Voronoi.SlidePrice
