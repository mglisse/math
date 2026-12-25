import Voronoi.AffineWalks.Tower

/-!
# Local affine observations suffice to bound the number of edges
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

open Towers

theorem graph [Fintype α] [Fintype ι] (s : LocalOrder V E P p t (11*r+1))
    (l : Fintype.card ι = 1787) (w : Refines V) (u : Tournament fun _ : Unit => P)
    (n : logStar (Fintype.card α)+2 ≤ r) :
    E.card ≤ 2^((r+1)*916+469) * ((E.image (V false)).card + (E.image (V true)).card) :=
  density s l w u (rank_cap E n)

end
end Voronoi.AffineWalks
