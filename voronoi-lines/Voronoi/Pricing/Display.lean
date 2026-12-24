import Voronoi.Pricing.Total

/-!
# The price of using the depth list in place of the time list
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k h n m j i r s t : ℕ}

open Repetition (bits)

theorem sparse : Paid (fun x => priceTest (x.D*2) (x.b-1)) := by
  have p := intervals.mono (g:=fun x => x.b-1) (fun _ => Nat.sub_le ..)
  exact (scaleD.charge.mul ((Charge.const 2).mul (Charge.exp p.linear))).mul
    ((Charge.const 2).mul (.const 1))

theorem with_test : Linear baseSize old (fun x =>
    bits (factor x.D x.b x.r x.h x.j * (1 + priceTest (x.D*2) (x.b-1))) + 1) :=
  (single_step.mul ((Charge.const 1).add sparse)).bit.add (.const 1)

/-- This estimate controls one descent of the original time list. -/
theorem descent : ∃ D K : ℕ, ∀ b r h : ℕ, 0 < b → h ≤ tower r → 2^(shortHeight h) ≤ tower r →
    bits (Short.price b h)+1 ≤
      (D + b + 2^r + 3)^K * (bits (Short.price (b+1) (shortHeight h))+1) := by
  obtain ⟨K,e⟩ := with_test.power
  obtain ⟨D,p⟩ := packing_nat (8*1+2)
  refine ⟨D,K,fun b r h g a c => ?_⟩
  have v : Short.price b h ≤ lift D b r h := Nat.find_min' _ (descend p g r h)
  refine (Nat.succ_le_succ (bit_mono v)).trans ?_
  rw [show D+b+2^r+3 = D+(b+1)+2^r+2 by omega]
  exact e ⟨D,b+1,r,h,shortHeight h,a,c⟩

end
end Voronoi.Pricing
