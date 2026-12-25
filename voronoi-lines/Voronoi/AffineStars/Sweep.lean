import Voronoi.StarLayers.Count
import Voronoi.WeakOrder.Arms

/-!
# Rankings of affine functions on local horizontal slices
-/

namespace Voronoi.AffineStars

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

/-- Room for an arm comparison, its two references and the observations
used to order each star. -/
def zone (k : ℕ) := WalkCharts.radius k + 2

def Valid (E : Finset (α × α)) (Y : α × α → ι → Sketch α h) (k l : ℕ)
    [Fintype ι] :=
  ∀ z ∈ E, ∀ e ∈ near E z (zone k), ∀ f ∈ near E z (zone k),
    Usually l (fun i => (Y z i).check e.1 e.2 f.1 f.2)

variable [Fintype ι] [LinearOrder ι]

structure Sweep (E : Finset (α × α)) (Y : α × α → ι → Sketch α h)
    (p : α → Form) (t : ι → α × α → ℝ) (k l : ℕ) : Prop where
  times : Times E univ t (zone k)
  rank : ∀ z ∈ E, ∀ i c d, (Y z i).r c < (Y z i).r d ↔
    value (p c) (t i z) < value (p d) (t i z)
  signs : ∀ z ∈ E, ∀ x ∈ E, ∀ i, (Y z i).side = (Y x i).side
  valid : Valid E Y k l
  diff : ∀ z ∈ E, ∀ i a, ∀ x ∈ E, ∀ y ∈ E, ends a x = ends a y → x ≠ y →
    (Y z i).r (ends (!a) x) ≠ (Y z i).r (ends (!a) y)

def Up (F : Finset (α × α)) (I : Finset ι) (Y : α × α → ι → Sketch α h) :=
  ∀ e ∈ F, ∀ i ∈ I, (Y e i).r e.1 < (Y e i).r e.2

end
end Voronoi.AffineStars
