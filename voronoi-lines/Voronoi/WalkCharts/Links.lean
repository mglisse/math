import Voronoi.LongGaps.Both
import Voronoi.OffsetWalks.Near

/-!
# Restricting split vertices to a neighborhood in the original graph
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

/-- Splitting a vertex can only delete adjacencies. -/
def Refines (V : Bool → α × α → β) :=
  ∀ ⦃e f a⦄, V a e = V a f → Meet e f

def patch (E : Finset (α × α)) (z : α × α) (h : ℕ) (S : Finset (α × α)) :=
  S ∩ near E z h

theorem mem : e ∈ patch E z h S ↔ e ∈ S ∧ Steps E z h e := by
  simp only [patch,mem_inter,mem_near]

theorem sub : patch E z h S ⊆ S := inter_subset_left

theorem mono (s : S ⊆ T) (l : m ≤ n) : patch E z m S ⊆ patch E z n T := by
  intro e t
  obtain ⟨u,v⟩ := mem.mp t
  exact mem.mpr ⟨s u,v.long l⟩

theorem through (s : S ⊆ E) (w : Refines V) (q : Arm V S P e a n f) : Steps E e n f := by
  induction q with
  | start t => exact .start (s t)
  | @step e g f a n t r _ q ih =>
    rw [add_comm]
    exact (Steps.next (.start (s t)) (w r) (s q.root)).join ih

end
end Voronoi.WalkCharts
