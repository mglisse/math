import Voronoi.StablePaint.Paint

/-!
# Local colorings given by affine functions of the observing height
-/

namespace Voronoi.StablePaint

open Finset AffinePieces Compression Fast
open scoped Classical
noncomputable section

open OffsetWalks WalkCharts WalkFees WalkLabels Slopes

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {D : ι → α × α → α × α → ℕ}
variable {L : α × α → Slopes.Form} {z₀ : ι → α × α → ℝ}


structure Scheme
    (V : Bool → α × α → β) (E : Finset (α × α)) (P : α × α → α × α → Prop)
    (D : ι → α × α → α × α → ℕ) (L : α × α → Form)
    (z₀ : ι → α × α → ℝ) (k M : ℕ) : Prop where
  ordered : ∀ e ∈ E, Ordered (near E e (reach k)) z₀
  affine : ∀ i z, z ∈ E → ∀ e, value (L e) (z₀ i z) = (D i z e : ℝ)
  bounded : ∀ i z, z ∈ E → ∀ e, D i z e ≤ M
  clear : ∀ i z, z ∈ E → Clear V (near E z (radius k)) P (D i z) (k+11) M

theorem Scheme.exact (s : Scheme V E P D L z₀ k M) (i : ι) :
    Exact E (D i) L (z₀ i) :=
  fun z l e _ => s.affine i z l e

theorem Scheme.plain (s : Scheme V E P D L z₀ k M)
    (Z : Bool → ℕ → α × α → α × α) (e : α × α) :
    Plain z₀ (near E e (reach k)) (fun i z => record (D i z) Z) := by
  intro a m f
  refine AffinePieces.single (L (Z a (m+1) f)) ?_
  intro i x u
  exact s.affine i x (mem_near.mp u).last _

end
end Voronoi.StablePaint
