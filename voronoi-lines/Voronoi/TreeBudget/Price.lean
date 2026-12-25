import Voronoi.TreeBudget.Count

/-!
# A polynomial cost in the two budget coefficients
-/

namespace Voronoi.TreeBudget

open Finset Exponent Exponent.Count Rounding Branches
open scoped Classical
noncomputable section

variable {α ι β γ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ]
variable {p q : ι → γ} {g : ι → Finset α} {w v : γ → ℕ}
variable {C D F G K L M n m h k : ℕ}

open Tier

theorem price {f u v x : ℕ → ℕ} (a : Rate .height 1 f) (b : Rate .height 1 u)
    (c : Rate .height 1 v) (d : Rate .height 1 x) :
    Rate .height 1 (fun h => toll (f h) (u h) (v h) (x h)) := by
  have t := (Rate.const 16).mul ((Rate.const 4).mul ((Rate.const 2).mul a))
  have s := (Rate.const 4).mul (((Rate.const 4).mul ((Rate.const 2).mul b)).add (.const 4))
  exact (((t.add t).mul ((Rate.const 2).mul (c.add (.const 1)))).mul (d.add (.const 1))).mul
    (((Rate.const 4).mul (((Rate.const 2).mul s).add (Rate.const 1))).pow 2)

theorem linear : toll C D F (L*K) ≤ (L+1)*toll C D F K := by
  have e : L*K+1 ≤ (L+1)*(K+1) := by nlinarith
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)).trans_eq (by unfold toll; ring)

end
end Voronoi.TreeBudget
