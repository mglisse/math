import Voronoi.Cubics.Words
import Voronoi.GenericLines

/-!
# Realizing cubic minima with affine lines in general position
-/

namespace Voronoi

/-- Each of the r interior samples gives a separate feature for each of m
adjacent pairs, on n+m+1 lines. See also `Cubics.realize` for the generic
line family and the injection into three-label features. -/
theorem cubics_to_generic_lines {n r : ℕ} (P : Fin n → Polynomial ℝ)
    (degree : ∀ i, (P i).natDegree ≤ 3) (z : Fin (r+2) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+2) → Fin n) (change : ∀ i j, i.val+1 = j.val → w i ≠ w j)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) (m : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n+m+1 ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        lineGeneralPosition L ∧ m*r ≤ (lineDiagram L).ncard := by
  obtain ⟨B,g,h⟩ := Cubics.count degree increasing change wins m
  obtain ⟨L,card,dim,p,b⟩ := Lines.affines g
  refine ⟨L,?_,dim,p,h.trans b⟩
  rw [card]
  change Fintype.card (Fin (m+1) ⊕ Fin n) = n+m+1
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

end Voronoi
