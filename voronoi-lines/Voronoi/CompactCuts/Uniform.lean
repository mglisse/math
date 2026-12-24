import Voronoi.CompactCuts.Lists
import Voronoi.Towers.Height

/-!
# A common cut for alternating lists at full tower height
-/

namespace Voronoi.CompactCuts

open Finset Agreement Synchrony
open Repetition (bits row)
open scoped Classical
noncomputable section

variable {a b c d i j k l m n p q r s t h M : ℕ} {A B : Finset ℕ}

open Towers

theorem short (h : M ≤ tower r + 1) : steps r M ≤ 2 := by
  induction r generalizing M with
  | zero => rw [Towers.base] at h; exact h
  | succ r ih =>
    rw [steps]
    apply ih
    rw [rise] at h
    have e : 1 < 2 ^ tower r := Nat.one_lt_two_pow (pos r).ne'
    have g : M < 2 ^ (tower r + 1) := by rw [pow_succ]; omega
    exact Nat.succ_le_succ (Nat.lt_succ_iff.mp
      (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) g))

theorem length_exact (r : ℕ) : Agreement.length r + 3 = 6 * 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Agreement.length,pow_succ,←mul_assoc,←ih]
    omega

theorem uniform (M : ℕ) :
    ∃ Q : Finset ℕ → Finset ℕ,
    (∀ A, (Q A).card ≤ (4*A.card)^(logStar M)*3) ∧
    ∀ A B f, Rising (Agreement.length (logStar M)) f →
      (∀ i < Agreement.length (logStar M), f i ≤ M) →
      Alternate (Agreement.length (logStar M)) A B f →
      Agreed (Agreement.length (logStar M)) f (Q A) (Q B) := by
  refine ⟨cuts (logStar M) M,?_,fun _ _ _ a b c => agree a b c⟩
  intro A
  refine (price _ _ _).trans ?_
  have h := short ((Towers.ceil M).trans (Nat.le_succ _))
  rw [cost,←mul_assoc,←mul_pow,mul_comm A.card]
  exact Nat.mul_le_mul_left _ (by omega)

end
end Voronoi.CompactCuts
