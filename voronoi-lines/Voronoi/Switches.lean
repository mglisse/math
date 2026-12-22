import Voronoi.Switches.Sets

/-!
# Many vertices and distinct sets of three and four nearest lines

At every change of the sampled minimizer in a cubic envelope we force a
vertex for each adjacent pair of vertical lines. Match each fourth contact
to an actual root of a difference of cubics. This controls the number of
times a given set of labels can be counted even after generic perturbation.
-/

namespace Voronoi

open Switches Exponent Exponent.Nearest
open scoped Classical

/-- With r changes of strict minimizer, one shared construction on n+m+1
lines gives m*r distinct vertices. It also gives at least m*r/3 distinct
sets of exactly three nearest lines and as many sets of exactly four. -/
theorem cubics_to_vertices {n r : ℕ} (P : Fin n → Polynomial ℝ)
    (degree : ∀ i, (P i).natDegree ≤ 3) (z : Fin (r+1) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+1) → Fin n) (change : ∀ i : Fin r, w i.castSucc ≠ w i.succ)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) (m : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n+m+1 ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧
        m*r ≤ {x | (nearestLines L x).ncard = 4}.ncard ∧
        {x | (nearestLines L x).ncard = 4}.ncard ≤ (lineDiagram L).ncard ∧
        ∀ t : ℕ, t = 3 ∨ t = 4 →
          m*r ≤ 3*{S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) |
            S.ncard = t ∧ ∃ x, nearestLines L x = S}.ncard := by
  let W : Word P r := ⟨z,w,degree,increasing,change,wins⟩
  obtain ⟨G⟩ := W.draw m
  obtain ⟨L,card,dim,g,size,f,inj,eq⟩ := Lines.affine_copy G.generic
  have v : {x | (nearestLines L x).ncard = 4} = vertexSet G.L := by
    ext x
    simp only [vertexSet,Set.mem_setOf,eq,Set.ncard_image_of_injective _ inj,
      Set.ncard_coe_finset]
  refine ⟨L,?_,dim,g,v.symm ▸ G.points,?_,?_⟩
  · rw [card]
    simp only [Cubics.Label,Fintype.card_sum,Fintype.card_fin]
    omega
  · rw [v]
    exact (vertices G.generic).2.trans size
  rintro t (rfl|rfl)
  · refine (G.size G.three of_three).trans (Nat.mul_le_mul_left _
      (count_sets 3 inj eq ?_))
    intro T h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨tri_card (G.diff i),G.face i⟩
  · refine (G.size G.four of_four).trans (Nat.mul_le_mul_left _
      (count_sets 4 inj eq ?_))
    intro T h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨quad_card (G.diff i),_,G.win i⟩

end Voronoi
