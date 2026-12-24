import Voronoi.Pricing.Paths

/-!
# Polynomial dependence on the packing bound, interval count and test length
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k h n m j i r s t : ℕ}

theorem combined_cost : Paid (fun x => expense x.D x.b x.r x.h x.j) := by
  have a := Charge.join branches.charge trees trees
  have z := Charge.series branches.charge a levels
  exact Charge.colours branches.charge (Charge.join branches.charge words z) steps

theorem single_step : Paid (fun x => factor x.D x.b x.r x.h x.j) :=
  (Charge.const 1).add (combined_cost.mul branches.charge)

/-- The exponent is absolute. In particular it is independent of the number of
intervals in the sparse graph test and the logarithmic depth r. -/
theorem one_step : ∃ K : ℕ, ∀ D b r h j : ℕ, h ≤ tower r → 2^j ≤ tower r →
    Repetition.bits (factor D b r h j) ≤
      (D + b + 2^r + 2)^K * (Repetition.bits (Short.price b j)+1) := by
  obtain ⟨K,e⟩ := single_step.bit.power
  exact ⟨K,fun D b r h j a c => e ⟨D,b,r,h,j,a,c⟩⟩

end
end Voronoi.Pricing
