import Voronoi.Cubics.Affine

/-!
# A necessary condition for an exact quadratic bound

This is a separate reduction. It is not used in the proof of the exponent.
A strict sequence of successive cubic minimizers gives many connected
three-label features even on generic lines. See `CUBICS.md`.
-/

namespace Voronoi

/-- Each of the r interior samples gives a separate feature for each of m
adjacent pairs, on n+m+1 lines. See also `Cubics.realize` for the generic
line family and the injection into three-label features. -/
theorem cubics_to_lines {n r : ℕ} (P : Fin n → Polynomial ℝ)
    (degree : ∀ i, (P i).natDegree ≤ 3) (z : Fin (r+2) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+2) → Fin n) (change : ∀ i j, i.val+1 = j.val → w i ≠ w j)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) (m : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
      L.card = n+m+1 ∧ (∀ i ∈ L, Module.finrank ℝ i.direction = 1) ∧
        m*r ≤ (lineDiagram L).ncard := by
  obtain ⟨L,card,dim,_,b⟩ := cubics_to_generic_lines P degree z increasing w change wins m
  exact ⟨L,card,dim,b⟩

/-- A quadratic bound for connected features implies a linear bound on the
number of successive strict minima on an envelope of cubic polynomials. -/
theorem cubic_envelope_of_quadratic {C : ℝ} (pos : 0 < C)
    (quad : ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
      (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
      ((lineDiagram L).ncard : ℝ) ≤ C * (L.card : ℝ)^2)
    {n r : ℕ} (P : Fin n → Polynomial ℝ) (degree : ∀ i, (P i).natDegree ≤ 3)
    (z : Fin (r+2) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+2) → Fin n) (change : ∀ i j, i.val+1 = j.val → w i ≠ w j)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) :
    (r : ℝ)+2 ≤ (9*C+2)*n := by
  obtain ⟨L,card,dim,b⟩ := cubics_to_lines P degree z increasing w change wins n
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos (w 0))
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ne : L.Nonempty := Finset.card_pos.mp (by omega)
  have size : (L.card : ℝ) ≤ 3*n := by exact_mod_cast (show L.card ≤ 3*n by omega)
  have h : (n : ℝ) * r ≤ C * (3*n)^2 := calc
    _ ≤ ((lineDiagram L).ncard : ℝ) := by exact_mod_cast b
    _ ≤ C * (L.card : ℝ)^2 := quad L ne dim
    _ ≤ C * (3*n)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) size 2) pos.le
  have e : (r:ℝ) ≤ 9*C*n := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by linarith)
    linarith
  linarith

end Voronoi
