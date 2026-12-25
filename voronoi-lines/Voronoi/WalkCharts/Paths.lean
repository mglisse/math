import Voronoi.WalkCharts.Supports

/-!
# Room for nine edges on every path
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

theorem farther (p : Paths V S T P Z h) (s : T ⊆ E) : Paths V S E P Z h :=
  ⟨p.start,fun _ e a i l => (p.run e a i l).mono s,p.vertex,p.link⟩

theorem fewer (p : Paths V S E P Z h) (s : T ⊆ S) : Paths V T E P Z h :=
  ⟨p.start,fun _ e => p.run (s e),p.vertex,fun _ e => p.link (s e)⟩

theorem paths (w : Refines V) (p : Paths V S E P Z h) :
    Paths V (patch E z m S) (near E z (m+h)) P Z h := by
  refine ⟨p.start,?_,p.vertex,fun _ t => p.link (sub t)⟩
  intro e t a i l
  obtain ⟨e',u⟩ := mem.mp t
  exact (arm Subset.rfl w (p.run e' a i l) u (h:=m+h) (by omega)).mono inter_subset_right

def reach (k : ℕ) := core k + 4
def radius (k : ℕ) := reach k + 9

theorem radius_eq (k : ℕ) : radius k = 4*k+19 := by
  unfold radius reach core
  omega

end
end Voronoi.WalkCharts
