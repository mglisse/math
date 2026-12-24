import Voronoi.Rulings.Costs

/-!
# One double logarithm and one arbitrary fixed iterate
-/

namespace Voronoi.Rulings

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Easy
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α] {L : α → Site R3}
variable {M : Finset (Finset α)} {X : Finset α → R3} {c : α → Fin 4}
variable {r n d q k m : ℕ} {f g : ℕ → ℕ}

open Agreement Ranges

theorem combined (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog 2 L.card * lineLog r L.card := by
  obtain ⟨C,c,f⟩ := integer r
  refine ⟨C,by positivity,?_⟩
  intro L l m
  obtain ⟨x,u,v,w⟩ := f L l m
  refine ⟨x,u,v,?_⟩
  have hn := Finset.card_pos.mpr l
  calc
    _ ≤ (C : ℝ) * (L.card : ℝ)^2 * steps 2 L.card * steps r L.card := by
      exact_mod_cast w
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (real_bound 2 hn) (by positivity)) (real_bound r hn)
        (by positivity) (by
          have a := real_min 2 L.card
          have : 0 ≤ lineLog 2 L.card := by linarith
          positivity)

end
end Voronoi.Rulings
