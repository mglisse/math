import Voronoi.AffineWalks.Transfer

/-!
# Density bound from the affine colors
-/

namespace Voronoi.AffineWalks

open Finset Log Compression Fast Chase OffsetWalks WalkCharts Slopes StablePaint AffinePieces
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {ι : Type} [LinearOrder ι] {t z₀ : ι → α × α → ℝ}
variable {p L : α × α → Form} {D : ι → α × α → α × α → ℕ}

theorem density [Fintype α] [Fintype ι] (s : LocalOrder V E P p t (11*r+1))
    (l : Fintype.card ι = StablePaint.layers) (w : Refines V) (u : Tournament fun _ : Unit => P)
    (h₀ : 2*E.card ≤ Towers.tower r) :
    ThinAt V E (2^((r+1)*916+469)) := by
  obtain ⟨_,_,_,_,d⟩ := RationalGrid.transform (Function.uncurry t) p
  exact StablePaint.density (s.scheme d) l w u h₀

end
end Voronoi.AffineWalks
