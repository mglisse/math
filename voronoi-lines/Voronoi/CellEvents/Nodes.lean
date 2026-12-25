import Voronoi.CellEvents.Support

/-!
# Using a single occupied node as both endpoints
-/

namespace Voronoi.CellEvents

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches Timeline
open scoped Classical
noncomputable section

variable {E α : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] {w : Node f → ℕ} {U : Finset (α × α)}
variable {T A B : Finset ℕ} {I : α × α → Finset ℕ} {P : α → Finset ℕ}
variable {F : α × α → Node f → Node f → Prop}
variable {C D K L n m h b : ℕ} {R : ℝ}

omit [Fintype α] in
theorem located (tr : Branches.Traversal w) {u : ↥T → Node f}
    (read : ∀ i, w (u i) = i.val)
    (obs : ∀ e, ∀ i ∈ I e, ∃ A, w A = i ∧ F e A A) :
    PathGrid.Located u (times T ∘ I) (fun _ => u) F := by
  refine ⟨?_,fun _ _ _ => le_rfl,?_⟩
  · intro e i h
    obtain ⟨A,r,a⟩ := obs e _ (mem.mp h)
    rwa [PathGrid.injective tr ((read i).trans r.symm)]
  intro _ i _ j _ A a d g k
  apply Subtype.ext
  rw [← read,← read,le_antisymm a d,le_antisymm g k]

end
end Voronoi.CellEvents
