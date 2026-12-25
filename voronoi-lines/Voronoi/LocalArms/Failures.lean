import Voronoi.LocalArms.Transfer

/-!
# Pay for only the two arms and their references
-/

namespace Voronoi.LocalArms

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars StarChecks Compression Chase
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α}

variable [Fintype ι] [LinearOrder ι]

def edges (k : ℕ) := 3 * (2*(k+11)+3)
def failures (k l : ℕ) := allowance l (edges k)

theorem Chosen.success (q : Chosen V E F S P I Y R p t k l) (x : z ∈ E)
    (w : W ⊆ S) (m : W ⊆ near E z (WalkCharts.radius k))
    (d : W.card ≤ 2*(k+11)+3) :
    Usually (failures k l) (Good Y z (near E z (zone k)) (expandSet R W)) :=
  good q.sweep x (zone_step (around q.same q.refs q.sub w m))
    ((expanded_size ..).trans (Nat.mul_le_mul_left 3 d))

def Common (U : Finset (α × α)) (J : Finset ι) (Y : α × α → ι → Sketch α h)
    (R : Bool → α × α → α × α) (τ : Bool) :=
  ∀ e ∈ U, ∀ i ∈ J, tag Y R e i = τ

end
end Voronoi.LocalArms
