import Voronoi.RunLists.Ends

/-!
# A common descendant puts each column on a single branch
-/

namespace Voronoi.BranchRows

open Finset Branches SpatialTree RunLists
open scoped Classical
noncomputable section

variable {ι α β Z : Type} {I : Finset ι} {E W : Finset Z} {z u v : Z}
variable {n b m k h : ℕ} {a : Bool} {V : Bool → Z → β} {l : Z → α × α}
variable {U : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {q r : ι → Node f} {w : Node f → ℕ} {e : ι → α × α}
variable {R : ι → ι → Prop} {X : Fin n → Z → ι} {i j t : Fin n}

/-- The order of the rows is reversed, from finer cells to coarser ones. -/
structure Rows (I : Finset ι) (q r : ι → Node f) (e : ι → α × α) (R : ι → ι → Prop)
    (X : Fin n → Z → ι) (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) : Prop where
  copies : StarTriples.Bounded V l E 1
  mem : ∀ i, ∀ z ∈ E, X i z ∈ I
  label : ∀ i, ∀ z ∈ E, e (X i z) = l z
  same : ∀ i j, ∀ z ∈ E, R (X i z) (X j z)
  below : ∀ i j, ∀ z ∈ E, q (X i z) ≤ r (X j z)
  order : ∃ w : Node f → ℕ, Traversal w ∧
    ∀ a i j, i < j → ∀ u ∈ E, ∀ v ∈ E, V a u = V a v → w (q (X j v)) < w (q (X i u))

namespace Rows
variable (s : Rows I q r e R X V l E)
include s

theorem along (m : z ∈ E) (lt : i < j) : q (X j z) < q (X i z) := by
  obtain ⟨w,ord,d⟩ := s.order
  have g : ¬ q (X i z) ≤ q (X j z) := fun h =>
    (d false i j lt z m z m rfl).not_ge (ord.mono h)
  exact lt_of_le_not_ge ((Node.chain (s.below j i z m) (s.below i i z m)).resolve_right g) g

end Rows

end
end Voronoi.BranchRows
