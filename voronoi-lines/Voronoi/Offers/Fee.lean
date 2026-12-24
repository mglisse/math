import Voronoi.Offers.Arbitrary

/-!
# Charging all the candidates with a double logarithm of the number of lines
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ} {C : Departure.Gauge}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

def fee (A : Departure.Net C) (h : ℕ) := (2*A.coeff + 1)*(Nat.log 2 h+2)

theorem fee_bound (A : Departure.Net C) (size : q ≤ n^4)
    (pay : q ≤ 2*A.cost m*m) : q ≤ fee A (Budget.levels n)*m := by
  by_cases cap : m ≤ n^4
  · refine pay.trans (Nat.mul_le_mul_right _ ?_)
    have b := A.price_le cap
    unfold fee
    rw [add_mul,one_mul,mul_assoc]
    omega
  have v : 1 ≤ fee A (Budget.levels n) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact (size.trans (le_of_not_ge cap)).trans (Nat.le_mul_of_pos_left _ v)

theorem bound (A : Departure.Net C) (pos : 1 ≤ n) (size : q ≤ n^4)
    (pay : q ≤ 2*A.cost m*m) :
    (q:ℝ) ≤ Repetition.constant (2*A.coeff+1) 0 1 * m * (1+Real.log (1+Real.log (n:ℝ))) := by
  have h : q ≤ (2*A.coeff+1) * (((Nat.log 2 (Budget.levels n)+2)^1 * (Budget.levels n)^0) * m) := by
    rw [pow_one,pow_zero,mul_one,← mul_assoc]
    exact fee_bound A size pay
  simpa only [pow_zero,mul_one,pow_one] using Repetition.convert_count pos h

end
end Voronoi.Offers
