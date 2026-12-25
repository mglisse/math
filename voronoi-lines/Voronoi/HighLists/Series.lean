import Voronoi.HighLists.Look

/-!
# The high band only needs to contain the chosen marks
-/

namespace Voronoi.HighLists

open Finset Exponent Exponent.Count Exponent.Nearest HighBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {K B γ ξ : ℝ} {i j : Fin n} {r s : Fin (S.k+2)} {N O P Q : R3}
variable {G : TestGraph S 0} {I : Finset S.label} {l l' : S.label}

/-- A fixed graph may choose its own pole, boxes and rows. -/
theorem series (test : Test d K γ ξ B b) (big : 1 ≤ K) (unit : ‖N‖ = 1)
    (far : 2*γ ≤ ‖P-Q‖) {X : Fin b → G.edge → Finset S.label}
    (hit : ∀ i e, S.Hit (X i e) (G.x e) (G.y e))
    (look : ∀ i e, Look S (X i e) (G.x e) (G.y e) N O P Q K ξ)
    (gap : ∀ ⦃i j⦄, i < j → ∀ e f, B*S.Z N (X i e) < S.Z N (X j f)) :
    SixEdges.Blocks G := by
  let row (i : Fin b) := G.edges.image (X i)
  let U := univ.biUnion row
  have inside (i : Fin b) : row i ⊆ U := subset_biUnion_of_mem row (mem_univ i)
  have read (I : Finset S.label) (h : I ∈ U) : I ∈ S.M ∧ HighAt S I N K := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact ⟨(hit i e).mem,(look i e).toHighAt⟩
  have sub : U ⊆ S.M := fun _ h => (read _ h).1
  have band : Tall.Band (S.within U sub) N K :=
    ⟨unit,big,fun _ h => (read _ h).2.diam,fun _ h => (read _ h).2.tall,
      fun _ h => (read _ h).2.high⟩
  have order ⦃i j : Fin b⦄ (lt : i < j) : ∀ u ∈ row i, ∀ v ∈ row j, B*S.Z N u < S.Z N v := by
    intro u a v c
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    obtain ⟨f,_,rfl⟩ := mem_image.mp c
    exact gap lt e f
  let A : Series (S.within U sub) ((S.within U sub).Z N) b B :=
    ⟨row,inside,fun i => G.exists_edge.image (X i),order⟩
  refine test.block (G:=restrict G sub) (A:=A) (W:=O) band far ?_
  intro e i
  have a : X i e ∈ row i := mem_image_of_mem (X i) (mem_univ e)
  have h := hit i e
  have l := look i e
  exact ⟨_,a,⟨inside i a,h.left,h.right,h.ne⟩,l.center,l.left,l.right⟩

end
end Voronoi.HighLists
