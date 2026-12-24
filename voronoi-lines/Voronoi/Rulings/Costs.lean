import Voronoi.Rulings.Transfer
import Voronoi.Ranges.PerPair

/-!
# Only the triple estimate pays for the common origin
-/

namespace Voronoi.Rulings

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Easy
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α] {L : α → Site R3}
variable {M : Finset (Finset α)} {X : Finset α → R3} {c : α → Fin 4}
variable {r n d q k m : ℕ} {f g : ℕ → ℕ}

open Exponent.Budget Repetition Agreement Ranges

theorem cost (n m q : ℕ) :
    bits (levels n)*m + bits (levels n)*m*q + 1 ≤
    3*steps 2 n*(m+m*q+1) := by
  have l := height_bits n
  have first : 1 ≤ 3*steps 2 n := (show 1 ≤ bits (levels n) from Nat.succ_pos _).trans l
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right m l)
    (Nat.mul_le_mul_right q (Nat.mul_le_mul_right m l))) first).trans_eq (by ring)

theorem integer (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * L.card^2 * steps 2 L.card * steps r L.card := by
  obtain ⟨K,p,h⟩ := Rulings.transfer
  obtain ⟨g,b,t⟩ := Ranges.tested (r+1)
  obtain ⟨f,u,a⟩ := Easy.quartets (r+1)
  have e := b.input height
  obtain ⟨C,c,y⟩ := absorb_input ((e.add (e.mul u)).add (Bound.const 1))
  refine ⟨K*3*C,by positivity,?_⟩
  intro L l m
  have hn := Finset.card_pos.mpr l
  obtain ⟨x,v,z,w⟩ := h L l m _ _ (t L.card) (a L.card _ (t L.card))
  have bnd := (cost L.card (g (levels L.card)) (f L.card)).trans
    (Nat.mul_le_mul_left _ (y L.card hn))
  exact ⟨x,v,z,w.trans
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K bnd)).trans_eq (by ring))⟩

end
end Voronoi.Rulings
