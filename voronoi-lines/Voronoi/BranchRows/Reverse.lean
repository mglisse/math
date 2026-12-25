import Voronoi.BranchRows.Chain

/-!
# Reversing the traversal in all columns at once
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

theorem reverse (o : Traversal w) (g : Observed I (w ∘ q) e R X V l E)
    (below : ∀ i j, ∀ z ∈ E, q (X i z) ≤ r (X j z)) :
    Rows I q r e R (X ∘ Fin.rev) V l E := by
  refine ⟨g.copies,fun i => g.mem _,fun i => g.label _,fun i j => g.same _ _,
    fun i j => below _ _,w,o,?_⟩
  intro a i j lt u m v b eq
  exact g.ord a _ _ (Fin.rev_lt_rev.mpr lt) _ b _ m eq.symm

end
end Voronoi.BranchRows
