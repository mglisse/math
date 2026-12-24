import Voronoi.Rates.Fees
import Voronoi.Anchors.Choose
import Voronoi.Breadth.Annuli
import Voronoi.Orders.Space.Choose

/-!
# Geometric upper bounds on the lengths selected in a spatial traversal
-/

namespace Voronoi.Rates

open Finset Tier Towers Ledger
open scoped Classical
noncomputable section

variable {a b d k n m i j r h : ℕ} {f g x y z : ℕ → ℕ}
open Agreement (steps)
open Current (rounds)

theorem recurrence (f : ℕ → ℕ) (k : ℕ) (s : ∀ i, f (i+1)+1 ≤ k*(f i+1)) (n : ℕ) :
    f n ≤ k^n*(f 0+1) := by
  apply (Nat.le_succ _).trans
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (s n).trans (Nat.mul_le_mul_left k ih)

theorem anchored (a b k : ℕ) :
    Anchors.amount a b k ≤ (3+b*2*(4+a))^k*2 := by
  apply recurrence (Anchors.amount a b) (3+b*2*(4+a)) _ k
  intro i
  rw [Anchors.amount]
  generalize Anchors.amount a b i = q
  nlinarith [Nat.zero_le (b*a*q),Nat.zero_le (b*q)]

theorem ordered (b k : ℕ) :
    Breadth.amount b k ≤ (2+b*2)^k*3 := by
  apply recurrence (Breadth.amount b) (2+b*2) _ k
  intro i
  rw [Breadth.amount]
  nlinarith

theorem space_eq (b k : ℕ) : Orders.Space.need b k = Anchors.amount 0 b k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Orders.Space.need,Anchors.amount,ih,Nat.add_zero]

end
end Voronoi.Rates
