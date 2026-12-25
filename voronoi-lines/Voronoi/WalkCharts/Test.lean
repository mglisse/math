import Voronoi.WalkCharts.Paths

/-!
# One common palette, local colorings
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

variable {c : α × α → α × α → ℕ}

/-- The palette is shared by the graph. The actual colors may depend
on the chosen observation edge z. -/
structure Test (V : Bool → α × α → β) (E S : Finset (α × α)) (P : α × α → α × α → Prop)
    (Z : Bool → ℕ → α × α → α × α) (A : Palette 4) (c : α × α → α × α → ℕ)
    (k M : ℕ) : Prop where
  split : Refines V
  selected : Paths V S E P Z 9
  clear : ∀ z ∈ E, Clear V (near E z (radius k)) P (c z) (k+11) M
  colors : ∀ z ∈ E, ∀ e ∈ patch E z (reach k) S, paint 4 M (record (c z) Z) e = A

theorem Test.along (d : Test V E S P Z A c k M) (l : z ∈ E) :
    Along V (patch E z (reach k) S) P (record (c z) Z) (2*4) M (k+2) :=
  tracks (paths d.split d.selected) (d.clear z l)

theorem Test.small (d : Test V E S P Z A c k M) (l : z ∈ E) :
    Rules V (patch E z (reach k) S) P (record (c z) Z) (2*4) M :=
  (d.along l).localRules

end
end Voronoi.WalkCharts
