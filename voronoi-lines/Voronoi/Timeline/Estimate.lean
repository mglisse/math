import Voronoi.Timeline.Iterate

/-!
# A loss smaller than every positive power of the logarithm
-/

namespace Voronoi.Timeline

open Finset
open scoped Classical
noncomputable section

variable {α β ι κ : Type} [Fintype α] [LinearOrder ι] [LinearOrder κ]
variable {H G E F : Finset (α × α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {T : Finset ι} {U : Finset κ} {z : ι → κ}
variable {a b d k m n r s t u D X Y Z : ℕ}

theorem power_cover (pk : 0 < k) (p : 0 < s) :
    ∃ r : ℕ, 1 ≤ r ∧ s ≤ r^k ∧ r^k ≤ 2^k*s := by
  have ex : ∃ r : ℕ, s ≤ r^k := ⟨s, Nat.le_self_pow (by omega) _⟩
  let r := Nat.find ex
  have a : s ≤ r^k := Nat.find_spec ex
  have z : r ≠ 0 := by
    intro e
    rw [e,zero_pow pk.ne'] at a
    omega
  refine ⟨r,by omega,a,?_⟩
  by_cases h : r = 1
  · rw [h,one_pow]
    exact Nat.succ_le_of_lt (by positivity)
  have f : (r-1)^k < s := lt_of_not_ge <| Nat.find_min ex (show r-1 < r by omega)
  calc
    _ ≤ (2*(r-1))^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ f.le

/-- The factor for lists of length at most `2^(s^j)`. Keeping it as a
function of j permits choosing j after the number of labels is known. -/
def factor : ℕ → ℕ → ℕ
  | 0, _ => 2
  | b+1, j => 2*(3*factor b (2*j*(2*j)))^(2*j)*2^(2*(2*j))

theorem estimate_at (b j : ℕ) (pj : 1 ≤ j) :
    1 ≤ factor b j ∧ ∀ s : ℕ, 1 ≤ s →
      Estimate b (2^(s^j)) (factor b j*s) (factor b j*s) := by
  induction b generalizing j with
  | zero =>
    rw [factor]
    exact ⟨by decide,fun s hs => Estimate.larger (base _) le_rfl
      (Nat.le_mul_of_pos_right _ hs) (Nat.le_mul_of_pos_right _ hs)⟩
  | succ b ih =>
    let k := 2*j
    have pk : 1 ≤ k := by unfold k; omega
    let C := factor b (k*k)
    obtain ⟨pC,hC⟩ := ih (k*k) (by exact Nat.succ_le_of_lt (by positivity))
    change 1 ≤ C at pC
    rw [factor]
    refine ⟨Nat.succ_le_of_lt (by positivity),fun s hs => ?_⟩
    obtain ⟨r,pr,x,y⟩ := power_cover (k:=2*k) (by positivity) hs
    have len : 2^(s^j) ≤ (2:ℕ)^((r^k)^k) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [← pow_mul,show k*k = 2*k*j by unfold k; ring,pow_mul]
      exact Nat.pow_le_pow_left x _
    have cost : r^k*(2*(3*(C*r))^k) ≤ 2*(3*C)^k*2^(2*k)*s := by
      calc
        _ = 2*(3*C)^k*r^(2*k) := by rw [← mul_assoc 3,mul_pow, mul_comm 2 k,pow_mul]; ring
        _ ≤ _ := by rw [mul_assoc (2*(3*C)^k)]; exact Nat.mul_le_mul_left _ y
    have h := hC r pr
    rw [pow_mul] at h
    exact Estimate.larger (raise (by exact Nat.succ_le_of_lt (by positivity))
      (by exact Nat.succ_le_of_lt (by positivity)) h) len cost cost

theorem estimate (b j : ℕ) (pj : 1 ≤ j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → Estimate b (2^(s^j)) (C*s) (C*s) :=
  ⟨_,estimate_at b j pj⟩

end
end Voronoi.Timeline
