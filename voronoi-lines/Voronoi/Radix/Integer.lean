import Voronoi.Radix.Samples

/-!
# Weighted count with the saving kept in the denominator
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

open Agreement
open Exponent Exponent.Count Nearest Arbitrary

variable {r : ℕ} {f g : ℕ → ℕ}

theorem cost (n m q : ℕ) :
    (unitCost (Budget.levels n)*m + unitCost (Budget.levels n)*m*q + 1) *
      divisor (Budget.levels n) ≤ 9 * steps 2 n * (m + m*q + 1) := by
  have p : 1 ≤ unitCost (Budget.levels n) := unit_pos _
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add (le_refl (_+_)) p)).trans ?_
  exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ (round n))

theorem integer (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard) *
        divisor (Budget.levels L.card) ≤
        C * L.card^2 * steps 2 L.card * steps r L.card := by
  obtain ⟨K,p,h⟩ := Rulings.transfer
  obtain ⟨g,b,t⟩ := tested (r+1)
  obtain ⟨f,u,a⟩ := Easy.quartets (r+1)
  have e := b.input Ranges.height
  obtain ⟨C,c,y⟩ := Rulings.absorb_input ((e.add (e.mul u)).add (Bound.const 1))
  refine ⟨K*9*C,by positivity,?_⟩
  intro L l m
  have hn := Finset.card_pos.mpr l
  obtain ⟨x,v,z,w⟩ := h L l m _ _ (t L.card) (a L.card _ (t L.card))
  have bnd := (cost L.card (g (Budget.levels L.card)) (f L.card)).trans
    (Nat.mul_le_mul_left _ (y L.card hn))
  refine ⟨x,v,z,(Nat.mul_le_mul_right _ w).trans ?_⟩
  linarith only [Nat.mul_le_mul_right (L.card ^ 2) (Nat.mul_le_mul_left K bnd)]

end
end Voronoi.Radix
