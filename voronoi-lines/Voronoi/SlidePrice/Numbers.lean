import Voronoi.SlidePrice.Words

/-!
# Numbers of layers and edge costs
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

def sameSign (r l : ℕ) := 2 * LocalArms.layers (11*r+1) l
def oneSide (r l : ℕ) := 4 * sameSign r l
def need (r l : ℕ) := 2 * oneSide r (l+l) + 1

def cost (B r : ℕ) := WalkFees.factor * (2^B * LocalArms.price r)
def orders (B r : ℕ) := OrderedLayers.lossAt B (cost B r) (2*B+1)
def price (B r : ℕ) := 2^B * orders B r

theorem cost_pos (B r : ℕ) : 0 < cost B r := by
  unfold cost WalkFees.factor LocalArms.price
  positivity

end
end Voronoi.SlidePrice
