import Voronoi.Postorder.Blocks

/-!
# A double logarithm for the forbidden pattern
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}

variable {C D : ℕ}

theorem Estimate.weaken (ih : Estimate r ι m C) (le : C ≤ D) : Estimate r ι m D :=
  fun _ _ _ a b c => (ih a b c).trans (Nat.mul_le_mul_right _ le)

theorem Estimate.next (ih : Estimate r ι (2^h) C) (cap : 4*u ≤ h) :
    Estimate r ι (2^(h+u)) (C+4) := by
  rw [pow_add]
  apply ih.extend (by positivity) (by positivity)
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Estimate.increase (ih : ∀ h ≤ 5*u, Estimate r ι (2^h) C) (a : ℕ) :
    ∀ h ≤ (5+a)*u, Estimate r ι (2^h) (C+4*a) := by
  induction a with
  | zero => simpa using ih
  | succ a ind =>
    intro h size
    rw [show (C+4*(a+1)) = C+4*a+4 by omega]
    by_cases small : h ≤ (5+a)*u
    · exact (ind h small).weaken (by omega)
    rw [show 5+(a+1) = 5+a+1 by omega,add_mul,one_mul] at size
    have low : 5*u ≤ (5+a)*u := Nat.mul_le_mul_right _ (by omega)
    have cut := ind (h-u) (by omega)
    have jump : 4*u ≤ h-u := by omega
    simpa only [Nat.sub_add_cancel (show u ≤ h by omega)] using cut.next jump

theorem lengths (r : α → ℕ) (ι : Type) [LinearOrder ι] (u : ℕ) :
    ∀ h ≤ 5*2^u, Estimate r ι (2^h) (32+20*u) := by
  induction u with
  | zero =>
    intro h l V S T _ sub size
    have cap : 2^h ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ 5 by simpa using l)
    calc
      _ ≤ ∑ _x ∈ V, 32 := sum_le_sum fun _ m => (card_le_card (sub m)).trans (size.trans cap)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega
  | succ u ind =>
    intro h l
    rw [pow_succ] at l
    have b : h ≤ (5+5)*2^u := by omega
    simpa only [show 32+20*u+4*5 = 32+20*(u+1) by omega] using Estimate.increase ind 5 h b

def factor (h : ℕ) : ℕ := 32+20*(Nat.log 2 h+1)

/-- At most a double logarithm per label and per time. -/
theorem Avoid.count (av : Avoid V r S) (sub : OnTimes V S T) (size : T.card ≤ 2^h) :
    ∑ x ∈ V, (S x).card ≤ factor h * (V.card + 2^h) := by
  have gt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) h
  exact lengths r ι (Nat.log 2 h+1) h (by omega) av sub size

end
end Voronoi.Postorder
