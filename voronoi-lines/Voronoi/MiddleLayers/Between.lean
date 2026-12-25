import Voronoi.MiddleLayers.Core

/-!
# Interpolating strict inequalities of affine functions
-/

namespace Voronoi.MiddleLayers

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces AffineWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}
variable {I J B : Finset ι} {b : ℕ} {i j l : ι}

theorem between {u v : Form} {s z y : ℝ} (a : s ≤ z) (b : z ≤ y)
    (l : value u s < value v s) (h : value u y < value v y) :
    value u z < value v z := by
  unfold value at *
  rcases le_total u.1 v.1 with f|f
  · linarith only [l,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr a)]
  linarith only [h,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr b)]

end
end Voronoi.MiddleLayers
