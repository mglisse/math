import Voronoi.AllIterates.Samples

/-!
# The complete diagram for arbitrary lines
-/

namespace Voronoi.AllIterates

open Finset Exponent Exponent.Count Nearest Arbitrary Budget Repetition Agreement
open scoped Classical
noncomputable section

variable {r n j h k d : ℕ} {f g : ℕ → ℕ}

theorem integer (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * L.card^2 * steps r L.card := by
  obtain ⟨K,p,h⟩ := Shadow.transfer
  obtain ⟨d,b,t⟩ := tested (r+1)
  obtain ⟨C,c,y⟩ := Ranges.absorb ((b.add (.const 1)).pow 2)
  refine ⟨K*C,by positivity,?_⟩
  intro L l m
  have hn := Finset.card_pos.mpr l
  obtain ⟨x,v,z,w⟩ := h L l m _ (t L.card)
  exact ⟨x,v,z,w.trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K (y L.card hn))).trans_eq (by ring))⟩

theorem combined (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog r L.card := by
  obtain ⟨C,c,f⟩ := integer r
  refine ⟨C,by positivity,?_⟩
  intro L l m
  obtain ⟨x,u,v,w⟩ := f L l m
  refine ⟨x,u,v,?_⟩
  calc
    _ ≤ (C : ℝ) * (L.card : ℝ)^2 * steps r L.card := by exact_mod_cast w
    _ ≤ _ := mul_le_mul_of_nonneg_left (Ranges.real_bound r (Finset.card_pos.mpr l))
      (by positivity)

end
end Voronoi.AllIterates
