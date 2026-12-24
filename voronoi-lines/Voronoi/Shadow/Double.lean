import Voronoi.Shadow.Transfer
import Voronoi.Repetition.Logarithms

/-!
# One conditional reduction for arbitrary lines and all three counts
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Budget
open scoped Classical
noncomputable section

/-- This is the hypothesis on tested triples in QUARTETS.md. It is
quantified over subfamilies and includes one coefficient per pair. -/
def TripleEstimate : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, 1 ≤ n → TripleCost n ((Nat.log 2 (levels n)+2)^k)

/-- The exponent on the double logarithm doubles in the reduction.
Extra winners, repeated contacts and arbitrary line positions are
permitted in the conclusion. -/
theorem combined (g : TripleEstimate) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard:ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1+Real.log (1+Real.log (L.card:ℝ)))^k := by
  obtain ⟨k,g⟩ := g
  obtain ⟨K,pos,f⟩ := transfer
  refine ⟨_,k*2,Repetition.constant_pos (Nat.mul_pos pos (by decide : 0 < 4)) 0 (k*2),?_⟩
  intro L l m
  have p := card_pos.mpr l
  let d := (Nat.log 2 (levels L.card)+2)^k
  obtain ⟨a,b,c,h⟩ := f L l m d (g _ p)
  refine ⟨a,b,c,?_⟩
  rw [← Nat.cast_add,← Nat.cast_add]
  have dp : 1 ≤ d := by unfold d; exact one_le_pow₀ (by omega)
  have t := Nat.pow_le_pow_left (show d+1 ≤ 2*d by omega) 2
  have u := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K t))
  have v := Repetition.convert_count (d:=0) (X:=K*4) (m:=L.card^2) (k:=k*2) (Y:=
    (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard) p
    (by rw [pow_mul]; exact u.trans_eq (by unfold d; ring))
  simpa only [Nat.cast_pow,pow_zero,mul_one] using v

end
end Voronoi.Shadow
