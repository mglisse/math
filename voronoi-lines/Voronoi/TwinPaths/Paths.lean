import Voronoi.TwinPaths.Fixed

/-!
# Two paths suffice for any two rank lists
-/

namespace Voronoi.TwinPaths

open Finset Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Repetition (row span row_low row_high)

def need : ℕ → ℕ
  | 0 => 1
  | k+1 => size (k+1) (need k)

theorem need_pos (k : ℕ) : 0 < need k := by
  cases k with
  | zero => decide
  | succ k => exact lt_trans (Nat.succ_pos _) (size_lt _ _)

theorem step (d : Step m k) : Step (size (k+1) m) (k+1) := by
  intro h l f g x y
  by_contra miss
  have t := reach d x y miss
  have w := size_lt (k+1) m
  have a : 0+m+1 < size (k+1) m := by omega
  have v : 0+m+1 < size (k+1) m-1 := by
    have e := end_size (k+1) m
    have p : m+1 < start m (k+1+1) := by
      simpa [start] using later (m:=m) (show 0 < k+1+1 by omega)
    omega
  rcases t a (by omega) (Or.inr v) with u|u <;> rw [zero_add] at u
  · exact miss (fixed _ _ t x y u (Nat.succ_pos _))
  exact miss (fixed _ _ t.swap y x u (Nat.succ_pos _)).swap

theorem paths (k : ℕ) : Step (need k) k := by
  induction k with
  | zero =>
    intro h l f g _ _
    exact ⟨0,by decide,0,by decide,Select.empty ..⟩
  | succ k ih => exact step ih

theorem bound (k : ℕ) : need k + 2 ≤ 3*(k+4)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have w := need_pos k
    have t : need (k+1) = (k+1+2)*(need k+2) := rfl
    have e := ih.trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_left (by omega : k+4 ≤ k+1+4) k))
    rw [t,pow_succ,← mul_assoc]
    exact le_trans (by nlinarith only [w, Nat.zero_le k] :
      (k+1+2)*(need k+2)+2 ≤ (need k+2)*(k+1+4)) (Nat.mul_le_mul_right _ e)

end
end Voronoi.TwinPaths
