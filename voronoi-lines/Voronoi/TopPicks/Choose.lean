import Voronoi.TopPicks.Block

/-!
# Keeping the path with each observation
-/

namespace Voronoi.TopPicks

open Finset Exponent Exponent.Count Exponent.Spatial Endpoint LocalGrid SpatialTree NodeRings
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : Levels S}
variable {D m b : ℕ} {O₀ : Z → Node p} {X₀ P : Fin n → Z → Node p}

variable [Nonempty ι] [LinearOrder ι] [Fintype Z] {v : ι → Node p}
variable {F : α × α → Node p → Node p → Prop} {t : α × α → ι → Node p}

theorem choose (k : 1 < K) (copies : CopiesAt f V L) (seq : LocalRings.Ordered V R)
    (w : ∀ e, Witnessed (fun _ => v) A (R e) (f e)) (s : PathGrid.Located v A t F) :
    ∃ O U : Z → Node p, ∃ X P : Fin n → Z → Node p, Distances V O X K ∧ DisjointPaths P X ∧
      (∀ e, F (labels (f e)) (U e) (O e)) ∧ ∀ i e, F (labels (f e)) (P i e) (X i e) := by
  choose u h l using fun e => (w e).1
  choose x y a using fun i e => (w e).2 i
  have b : Selected v f R (v ∘ u) (fun i => v ∘ x i) :=
    ⟨l,fun e i => a i e⟩
  have r := b.ordered k.le copies seq
  refine ⟨_,fun e => t (labels (f e)) (u e),_,fun i e => t (labels (f e)) (x i e),r,
    ⟨fun i e => s.low _ _ (y i e),?_⟩,fun e => s.data _ _ (h e),fun i e => s.data _ _ (y i e)⟩
  intro e i j c a b d g
  exact distinct r k e (congrArg v (s.apart _ _ (y i e) _ (y j e) c a b d g))

end
end Voronoi.TopPicks
