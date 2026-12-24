import Voronoi.Agreement.Common

/-!
# Size of the independently prepared lists
-/

namespace Voronoi.Agreement

open Finset Repetition Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

/-- Iterate the binary length r times. -/
def steps : ℕ → ℕ → ℕ
  | 0, m => m
  | r+1, m => steps r (bits m)

theorem steps_succ (r m : ℕ) : steps (r+1) m = bits (steps r m) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih => exact ih (bits m)

def power : ℕ → ℕ
  | 0 => 1
  | r+1 => 2 * power r + 1

theorem power_pos (r : ℕ) : 0 < power r := by
  cases r <;> simp [power]

theorem indices_size (A : Finset ℕ) : (indices A).card ≤ A.card^2 := by
  rw [sq]
  exact Exponent.Storage.union_card_le _ _ (fun i _ => card_image_le)

def cost (r M : ℕ) := 4^r * (steps r M + 1)

theorem cost_pos (r M : ℕ) : 0 < cost r M := by unfold cost; positivity

theorem size (r M : ℕ) (A : Finset ℕ) :
    (cuts r M A).card ≤ A.card^(power r)*cost r M := by
  induction r generalizing A M with
  | zero =>
    simp only [power,pow_one,cost,pow_zero,steps,one_mul,cuts]
    exact Exponent.Storage.union_card_le _ _ (fun i _ => (card_range _).le)
  | succ r ih =>
    have sum : (cuts (r+1) M A).card ≤ A.card +
        A.card * ((A.card^2)^power r * cost r (bits M) * 3) := by
      rw [cuts]
      refine (card_union_le ..).trans (Nat.add_le_add_left ?_ _)
      refine Exponent.Storage.union_card_le _ _ fun a _ => ?_
      refine (Exponent.Storage.union_card_le _ _ fun i _ => boundaries_size i _).trans
        (Nat.mul_le_mul_right _ ((ih (bits M) (indices A)).trans ?_))
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (indices_size _) _)
    have h := cost_pos r (bits M)
    have le : A.card ≤ A.card^(2*power r+1)*cost r (bits M) :=
      (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _ h)
    have e : cost (r+1) M = 4*cost r (bits M) := by rw [cost,cost,steps,pow_succ]; ring
    rw [power,e]
    refine sum.trans ((Nat.add_le_add_right le _).trans_eq ?_)
    rw [pow_succ,pow_mul]
    ring

/-- Proposals in a list of m times. Boundedly many successive logarithms
are available, at the price of a longer alternating sequence. -/
theorem menu (r M : ℕ) :
    ∃ Q : Finset ℕ → Finset ℕ, (∀ A, (Q A).card ≤ A.card^power r * cost r M) ∧
      ∀ A B f, Rising (length r) f → (∀ i < length r, f i ≤ M) →
        Alternate (length r) A B f → Agreed (length r) f (Q A) (Q B) :=
  ⟨cuts r M,size r M,fun _ _ _ a b c => agree a b c⟩

end
end Voronoi.Agreement
