import Voronoi.SlidePrice.First

/-!
# Orienting each edge using its own heights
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

def side (Y : α × α → ι → Sketch α h) (e : α × α) (i : ι) :=
  decide ((Y e i).r e.1 < (Y e i).r e.2)

omit [Fintype α] [Fintype ι] [LinearOrder ι] in
theorem sides (j : ∀ e ∈ E, ∀ i, (Y e i).r e.1 ≠ (Y e i).r e.2) (u : ∀ e ∈ E, ∀ i ∈ I, side Y e i = τ) :
    Up E I Y ∨ Up E I (AffineStars.flip Y) := by
  cases τ
  · right
    intro e m i n
    apply (Y e i).rev_lt.mpr
    exact lt_of_le_of_ne (le_of_not_gt (fun b => Bool.noConfusion
      ((u e m i n).symm.trans (decide_eq_true b)))) (fun w => j _ m i w.symm)
  exact .inl fun e m i n => of_decide_eq_true (u e m i n)

end
end Voronoi.SlidePrice
