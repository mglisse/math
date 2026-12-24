import Voronoi.Ranges.PerPair

/-!
# The cost of the quartet transfer

Square the majorant before absorbing the polynomial in a further
logarithm. The power of the final iterated logarithm stays one.
-/

namespace Voronoi.Ranges

open Exponent.Budget Repetition Agreement
noncomputable section

variable {r n m j h k d : ℕ} {f g : ℕ → ℕ}

open Exponent

theorem square (n m : ℕ) :
    (bits (levels n)*m + 1)^2 ≤ (3 * steps 2 n)^2 * (m+1)^2 := by
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_add _ m,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (height_bits n))
    (le_trans (show 1 ≤ bits (levels n) from Nat.succ_pos _) (height_bits n))

theorem integer (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * L.card^2 * (steps 2 L.card)^2 * steps r L.card := by
  obtain ⟨K,p,h⟩ := Shadow.transfer
  obtain ⟨g,b,t⟩ := tested (r+1)
  obtain ⟨C,c,y⟩ := absorb ((b.add (.const 1)).pow 2)
  refine ⟨K*9*C,by positivity,?_⟩
  intro L l m
  have hn := Finset.card_pos.mpr l
  obtain ⟨x,u,v,w⟩ := h L l m _ (t L.card)
  have f := (square L.card (g (levels L.card))).trans (Nat.mul_le_mul_left _ (y L.card hn))
  exact ⟨x,u,v,w.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K f)).trans_eq (by ring))⟩

theorem combined (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * (lineLog 2 L.card)^2 * lineLog r L.card := by
  obtain ⟨C,c,f⟩ := integer r
  refine ⟨C,by positivity,?_⟩
  intro L l m
  obtain ⟨x,u,v,w⟩ := f L l m
  refine ⟨x,u,v,?_⟩
  have hn := Finset.card_pos.mpr l
  calc
    _ ≤ (C : ℝ) * (L.card : ℝ)^2 * (steps 2 L.card : ℝ)^2 * steps r L.card := by
      exact_mod_cast w
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (real_bound 2 hn) _)
        (by positivity)) (real_bound r hn) (by positivity) (by positivity)

end
end Voronoi.Ranges
