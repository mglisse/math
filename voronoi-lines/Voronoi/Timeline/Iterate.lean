import Voronoi.Timeline.Combine

/-!
# From a list of length n to one of length n to the power u
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

variable {q i : ℕ}

theorem iterate_step (p : 0 < n) (q₂ : 2 ≤ q) (pZ : 1 ≤ Z) (pu : 1 ≤ u)
    (s : Estimate b (n^u) Z Z) (t : Estimate (b+1) n (u*q) (u*q)) (hi : i ≤ u) :
    Estimate (b+1) (n^i) ((Z*q)*u) ((Z*q)*u + (2*i)*(Z*q)) := by
  induction i with
  | zero =>
    rw [pow_zero]
    have : 0 < q := by omega
    apply singleton
    exact Nat.succ_le_of_lt (by positivity)
  | succ i ih =>
    rw [pow_succ,mul_add,mul_one]
    exact combine (pow_pos p _) q₂ pZ
      (s.larger (Nat.pow_le_pow_right p (Nat.le_of_succ_le hi)) le_rfl le_rfl)
      t (ih (Nat.le_of_succ_le hi))

theorem iterate (p : 0 < n) (q₂ : 2 ≤ q) (pZ : 1 ≤ Z) (pu : 1 ≤ u)
    (s : Estimate b (n^u) Z Z) (t : Estimate (b+1) n (u*q) (u*q)) :
    Estimate (b+1) (n^u) (u*(3*Z*q)) (u*(3*Z*q)) := by
  apply Estimate.larger (iterate_step p q₂ pZ pu s t le_rfl) le_rfl
  · nlinarith only [Nat.zero_le (Z*q*u)]
  · exact le_of_eq (by ring)

theorem short (b m Y : ℕ) : Estimate b m m Y := by
  intro α ι _ _ E A P T D w sub _ _ _
  calc
    mass E A ≤ ∑ _e ∈ E, m :=
      sum_le_sum fun e he => (card_le_card (sub _ he)).trans w
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm E.card]; omega

theorem raise (pZ : 1 ≤ Z) (pu : 1 ≤ u) (s : Estimate b (2^(u^k)) Z Z) :
    Estimate (b+1) (2^(u^k)) (u*(2*(3*Z)^k)) (u*(2*(3*Z)^k)) := by
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,mul_one]
    apply Estimate.larger (short _ _ 0) le_rfl (Nat.le_mul_of_pos_left _ pu) (Nat.zero_le _)
  | succ k ih =>
    have sm : 2^(u^k) ≤ (2:ℕ)^(u^(k+1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right pu k.le_succ)
    have qp : 2 ≤ 2*(3*Z)^k := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ u,pow_mul] at s ⊢
    rw [pow_succ u,pow_mul] at sm
    rw [show 2*(3*Z)^(k+1) = 3*Z*(2*(3*Z)^k) by ring]
    apply iterate (by positivity) qp pZ pu s (ih (s.larger sm le_rfl le_rfl))

end
end Voronoi.Timeline
