import Voronoi.WalkCharts.Face
import Voronoi.Slopes.Bound

/-!
# One affine function on each edge
-/

namespace Voronoi.WalkLabels

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts Slopes
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

/-- The observations are exact at the chosen heights. Values elsewhere
and values far from the observing edge have no ordering requirements. -/
def Exact (E : Finset (α × α)) (c : α × α → α × α → ℕ)
    (p : α × α → Form) (t : α × α → ℝ) :=
  ∀ z ∈ E, ∀ e ∈ E, value (p e) (t z) = (c z e : ℝ)

def line (A : Palette 4) (p : α × α → Form) (Z : Bool → ℕ → α × α → α × α)
    (a : Bool) (e : α × α) : Form :=
  let i := LongGaps.index (α × α) A a
  p (Z a (i+2) e) - p (Z a (i+1) e)

theorem at_height (d : Test V E S P Z A c k M) (l : z ∈ E) (u : Exact E c p t)
    (h : e ∈ S) (a : Bool) (pos : 0 < gap A (c z) Z a e) :
    value (line A p Z a e) (t z) = (gap A (c z) Z a e : ℝ) := by
  let i := LongGaps.index (α × α) A a
  have b : i < 2*4 := LongGaps.index_lt _ A a le_rfl
  change value (p (Z a (i+2) e) - p (Z a (i+1) e)) (t z) = _
  rw [difference,u z l _ (d.selected.run h a (i+2) (by omega)).last,
    u z l _ (d.selected.run h a (i+1) (by omega)).last]
  change 0 < c z (Z a (i+2) e) - c z (Z a (i+1) e) at pos
  exact (Nat.cast_sub (show c z (Z a (i+1) e) ≤ c z (Z a (i+2) e) by omega)).symm

end
end Voronoi.WalkLabels
