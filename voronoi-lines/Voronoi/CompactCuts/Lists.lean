import Voronoi.CompactCuts.Adjacent

/-!
# A linear exponent in the number of logarithms
-/

namespace Voronoi.CompactCuts

open Finset Agreement Synchrony
open Repetition (bits row)
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

theorem price (r M : ℕ) (A : Finset ℕ) :
    (cuts r M A).card ≤ A.card ^ r * cost r M := by
  induction r generalizing A M with
  | zero =>
    simp only [cost,pow_zero,steps,one_mul,cuts]
    refine le_trans (b := (range (M+1)).card) (card_le_card ?_) (card_range _).le
    intro x g
    obtain ⟨_,_,p⟩ := mem_biUnion.mp g
    exact p
  | succ r ih =>
    have sum : (cuts (r+1) M A).card ≤ A.card +
        A.card * (A.card^r * cost r (bits M) * 3) := by
      rw [cuts]
      refine (card_union_le ..).trans (Nat.add_le_add_left ?_ _)
      refine Exponent.Storage.union_card_le _ _ fun a _ => ?_
      refine (Exponent.Storage.union_card_le _ _ fun i _ => boundaries_size i _).trans
        (Nat.mul_le_mul_right _ ((ih (bits M) (indices A)).trans ?_))
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (scales _) _)
    have h := cost_pos r (bits M)
    have le : A.card ≤ A.card^(r+1)*cost r (bits M) :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _ h)
    have e : cost (r+1) M = 4*cost r (bits M) := by rw [cost,cost,steps,pow_succ]; ring
    rw [e]
    refine sum.trans ((Nat.add_le_add_right le _).trans_eq ?_)
    rw [pow_succ]
    ring

end
end Voronoi.CompactCuts
