import Voronoi.LocalArms.References

/-!
# The fixed choices and the data for one comparison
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

structure Chosen (V : Bool → α × α → β) (E F S : Finset (α × α))
    (P : α × α → α × α → Prop) (I : Finset ι) (Y : α × α → ι → Sketch α h)
    (R : Bool → α × α → α × α) (p : α → Form) (t : ι → α × α → ℝ) (k l : ℕ) : Prop where
  sweep : Sweep E Y p t k l
  sub : F ⊆ E
  same : Retains V
  fixed : StarLayers.Fixed V F I (colors E Y) P
  up : Up F I Y
  refs : Refs V F S P R

structure Trial (E W : Finset (α × α)) (I : Finset ι) (Y : α × α → ι → Sketch α h)
    (R : Bool → α × α → α × α) (k : ℕ) (z : α × α) (i : ι) (τ : Bool) : Prop where
  mem : z ∈ E
  layer : i ∈ I
  near : W ⊆ OffsetWalks.near E z (WalkCharts.radius k)
  tags : ∀ e ∈ W, tag Y R e i = τ
  good : Good Y z (OffsetWalks.near E z (zone k)) (expandSet R W) i

theorem Chosen.range (a : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) : expandSet R W ⊆ near E z (room k) :=
  around a.same a.refs a.sub w b.near

theorem Chosen.oriented (a : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) : WeakOrder.Up (Y z i) Prod.fst Prod.snd (expandSet R W) :=
  b.good.up (zone_step (a.range w b)) a.up (a.refs.contains w) b.layer

end
end Voronoi.LocalArms
