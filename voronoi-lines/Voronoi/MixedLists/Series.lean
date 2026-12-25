import Voronoi.MixedLists.Look

/-!
# The observed marks alone form a mixed series
-/

namespace Voronoi.MixedLists

open Finset Exponent Exponent.Count Exponent.Nearest MixedBlocks
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K D A c M H R C B η δ ξ : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {G : TestGraph S 0} {r s : Fin (S.k+2)}

theorem series (test : Test d C c η δ ξ B b) (unit : ‖N‖ = 1)
    {X : Fin b → G.edge → Finset S.label}
    (hit : ∀ i e, S.Hit (X i e) (G.x e) (G.y e))
    (look : ∀ i e, Look S (X i e) (G.x e) (G.y e) N U C c η δ ξ)
    (cl : ∀ e f, ‖(S.L (G.x e)).u-(S.L (G.x f)).u‖ ≤ ξ/2)
    (cr : ∀ e f, ‖(S.L (G.y e)).u-(S.L (G.y f)).u‖ ≤ ξ/2)
    (gap : ∀ ⦃i j⦄, i < j → ∀ e f, B*S.rad N (X i e) < S.rad N (X j f)) :
    SixEdges.Blocks G := by
  let row (i : Fin b) := G.edges.image (X i)
  let F := univ.biUnion row
  have inside (i : Fin b) : row i ⊆ F := subset_biUnion_of_mem row (mem_univ i)
  have read (I : Finset S.label) (h : I ∈ F) : ∃ i e, I = X i e := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact ⟨i,e,rfl⟩
  have sub : F ⊆ S.M := by
    intro I h
    obtain ⟨i,e,rfl⟩ := read _ h
    exact (hit i e).mem
  let Y := S.within F sub
  have order ⦃i j : Fin b⦄ (lt : i < j) : ∀ u ∈ row i, ∀ v ∈ row j, B*S.rad N u < S.rad N v := by
    intro u a v c
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    obtain ⟨f,_,rfl⟩ := mem_image.mp c
    exact gap lt e f
  let A : Series Y (Y.rad N) b B := ⟨row,inside,fun i => G.exists_edge.image (X i),order⟩
  refine test.block (G:=HighLists.restrict G sub) (A:=A) ⟨unit,?_⟩ ?_ ?_ ?_ ⟨?_,?_,?_⟩
  · intro j h
    obtain ⟨i,e,rfl⟩ := read _ h
    exact (look i e).data
  · intro j h
    obtain ⟨i,e,rfl⟩ := read _ h
    exact (look i e).away
  · intro f j h k₀
    obtain ⟨i,e,rfl⟩ := read _ h
    change ‖S.Q (X i e) (G.x f)‖ ≤ δ*S.d (X i e)
    rw [left (G:=G) e f (hit i e) k₀]
    exact (look i e).pin
  · intro f j h k₀
    obtain ⟨i,e,rfl⟩ := read _ h
    change η*S.d (X i e) ≤ ‖S.Q (X i e) (G.y f)‖
    rw [right (G:=G) e f (hit i e) k₀]
    exact (look i e).far
  · change Mixed.Cluster G.A ξ
    intro a b
    obtain ⟨e,rfl⟩ := G.usedL a
    obtain ⟨f,rfl⟩ := G.usedL b
    exact cl e f
  · change Mixed.Cluster G.B ξ
    intro a b
    obtain ⟨e,rfl⟩ := G.usedR a
    obtain ⟨f,rfl⟩ := G.usedR b
    exact cr e f
  have a (i e) : X i e ∈ row i := mem_image_of_mem (X i) (mem_univ e)
  refine ⟨⟨X,a,fun i e => ⟨inside i (a i e),(hit i e).left,(hit i e).right,(hit i e).ne⟩,
    fun _ _ _ _ => rfl⟩,?_⟩
  intro i e j f
  change ‖S.T N (X i e)-S.T N (X j f)‖ ≤ ξ
  have z := norm_sub_le_norm_sub_add_norm_sub (S.T N (X i e)) U (S.T N (X j f))
  rw [norm_sub_rev U] at z
  linarith only [z,(look i e).near,(look j f).near]

end
end Voronoi.MixedLists
