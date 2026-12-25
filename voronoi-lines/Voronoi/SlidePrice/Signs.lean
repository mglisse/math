import Voronoi.SlidePrice.Numbers

/-!
# Fixing a common sign of the left reference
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

theorem signs (q : LocalArms.Chosen V E F S P I Y R p t (11*r+1) l)
    (m : sameSign r l < I.card) (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt V S (2^Fintype.card ι * LocalArms.price r) :=
  word (LocalArms.tag Y R) m fun _ v _ y n _ u => LocalArms.graph q v y u n.le h₀

end
end Voronoi.SlidePrice
