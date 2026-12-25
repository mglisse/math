import Voronoi.NodeRings.Gaps

/-!
# Choosing the nodes of the graph test
-/

namespace Voronoi.NodeRings

open Finset Exponent.Count Endpoint LocalGrid SpatialTree
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}

variable [Nonempty ι] [LinearOrder ι] [Fintype Z]

theorem choose (k : 1 ≤ K) (copies : CopiesAt f V L) (seq : LocalRings.Ordered V R)
    (w : ∀ e, Witnessed (fun _ => u) A (R e) (f e))
    {P : α × α → U → Prop} (data : ∀ e, ∀ i ∈ A e, P e (u i)) :
    ∃ O, ∃ X : Fin n → Z → U, Distances V O X K ∧ (∀ e, P (labels (f e)) (O e)) ∧
      ∀ i e, P (labels (f e)) (X i e) := by
  choose v h l using fun e => (w e).1
  choose x p m using fun i e => (w e).2 i
  have t : Selected u f R (u ∘ v) (fun i => u ∘ x i) :=
    ⟨l,fun e i => m i e⟩
  exact ⟨_,_,t.ordered k copies seq,fun e => data _ _ (h e),fun i e => data _ _ (p i e)⟩

end
end Voronoi.NodeRings
