import Voronoi.Incidence.Affine

/-!
# Incidences and label memberships of nearest-line features
-/

namespace Voronoi

/-- The same exponent bounds the total number of labels over all features
plus the number of ordered pairs of features where the closure of the first
meets the second. This holds even for degenerate line arrangements. -/
theorem line_voronoi_incidences {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineMemberships L).ncard : ℝ) + (lineIncidences L).ncard ≤
        C * (L.card : ℝ) ^ ((2 : ℝ) + ε) := by
  obtain ⟨K,k,t⟩ := Lines.combined_transfer
  obtain ⟨C,c,g⟩ := Arbitrary.transfer_growth pos
  refine ⟨K*C,by positivity,?_⟩
  intro L ne h
  obtain ⟨G,one,generic,r⟩ := g _ (Finset.card_pos.mpr ne)
  obtain ⟨_,fm,fi,b⟩ := t L ne h G one generic
  rw [add_assoc] at b
  have v := (Nat.le_add_left _ _).trans b
  refine ⟨fm,fi,?_⟩
  rw [mul_assoc]
  calc
    _ ≤ (↑(K * Arbitrary.transferCost L.card G) : ℝ) := by exact_mod_cast v
    _ ≤ _ := by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg K)

end Voronoi
