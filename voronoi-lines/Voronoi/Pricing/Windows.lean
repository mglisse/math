import Voronoi.Pricing.Bill

/-!
# The two charges from the cut agreement rule
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l d₁ b₁ j₁ h₁ r₁ k₁ : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

theorem need_poly (b : Poly B b₁) (r : Poly B (fun x => 2^(r₁ x))) :
    Poly B (fun x => Agreement.need (r₁ x) (b₁ x)) := by
  refine Poly.mul ?_ b
  refine ((Poly.const 6).mul r).mono fun x => ?_
  have h := CompactCuts.length_exact (r₁ x)
  omega

theorem cost_poly (r : Poly B (fun x => 2^(r₁ x))) (h : ∀ x, f x ≤ tower (r₁ x)) :
    Poly B (fun x => Agreement.cost (r₁ x) (f x)) := by
  refine (r.exp_base 4).mul ?_
  exact (Poly.const 3).mono fun x =>
    Nat.succ_le_succ (CompactCuts.short ((h x).trans (Nat.le_succ _)))

theorem fee_cost (b : Poly B b₁) (r : Poly B (fun x => 2^(r₁ x)))
    (h : ∀ x, h₁ x ≤ tower (r₁ x)) (j : ∀ x, 2^(j₁ x) ≤ tower (r₁ x)) :
    Charge B W (fun x => fee (b₁ x) (r₁ x) (h₁ x) (j₁ x)) :=
  ((Charge.const 2).mul (bill_cost (moment_cost b r) (Poly.log_of_exp r) h)).mul
    ((cost_poly r j).charge.power b)

end
end Voronoi.Pricing
