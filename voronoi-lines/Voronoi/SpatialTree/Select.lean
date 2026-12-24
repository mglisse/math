import Voronoi.SpatialTree.Walks

/-!
# Selecting annuli of cells in either traversal
-/

namespace Voronoi.SpatialTree

open Finset Exponent Exponent.Count Exponent.Spatial Log Anchors
open scoped Classical
noncomputable section

variable {E ι α β γ δ : Type} [MetricSpace E] {S : Finset E} {x y z : E}
variable {K a b R : ℝ} {D B h n m t u j k r : ℕ}

theorem first_in {T : Finset ι} {i : ι} {V : ι → Finset E}
    {f : Grid S} (hi : i ∈ allIn f T V 0 z) (m : x ∈ V i) : x = z := by
  simpa only [f.first] using (mem_filter.mp hi).2 _ m

namespace Node

variable {f : Levels S} {A B C : Node f}

variable {w : Node f → ℕ} [Fintype γ] [Nonempty γ]

theorem rows {a : Fin n → γ → Node f}
    (ordered : ∀ i j, i < j → ∀ u v, w (a i u) < w (a j v)) :
    Rows (grid f) w univ (fun i => univ.image (a i)) (fun i => univ.image (a i)) 0 := by
  let V := fun i => univ.image (a i)
  let e := Classical.arbitrary γ
  have full (i) : (V i).Nonempty := ⟨_,mem_image_of_mem (a i) (mem_univ e)⟩
  have sort (i j) (l : i < j) (A) (h : A ∈ V i) (B) (k : B ∈ V j) : w A < w B := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,rfl⟩ := mem_image.mp k
    exact ordered _ _ l x y
  refine ⟨⟨fun i _ => full i,fun i _ => subset_univ _,fun i _ j _ => sort i j⟩,
    fun i _ => full i,fun i _ => subset_univ _,?_,?_⟩
  · intro z
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨A,h⟩ := full i
    obtain ⟨B,k⟩ := full j
    have d : A = B := (first_in hi h).trans (first_in hj k).symm
    subst B
    exact le_antisymm (le_of_not_gt fun l => (sort j i l _ k _ h).false)
      (le_of_not_gt fun l => (sort i j l _ h _ k).false)
  intro t z
  apply nonpos_iff_eq_zero.mpr
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨x,m,h⟩ := (mem_filter.mp hi).2
  exact h _ m Iff.rfl

theorem select (o : Branches.Traversal w) {a : Fin n → γ → Node f}
    (ordered : ∀ i j, i < j → ∀ u v, w (a i u) < w (a j v))
    (p : 0 < K) (pack : Packing (E × ℝ) (64*K+2) D) (size : amount 0 D k ≤ n) :
    ∃ Z : Node f, ∃ d : Annuli k K, ∃ b : Fin k → Fin n,
      ∀ t u, dist (a (b t) u) Z ∈ Set.Icc (d.lo t) (d.hi t) := by
  let V := fun i => univ.image (a i)
  have r := add_pos_of_nonneg_of_pos (Spatial.nonneg (univ.biUnion V)) one_pos
  obtain ⟨Z,_,d,_,_,_,s⟩ := annuli (ranks o) (rows ordered) p (packing pack)
    (by simpa using size) r (le_add_of_nonneg_right zero_le_one)
  choose b _ h using s
  exact ⟨Z,d,b,fun t u => h t _ (mem_image_of_mem _ (mem_univ u))⟩

end Node

end
end Voronoi.SpatialTree
