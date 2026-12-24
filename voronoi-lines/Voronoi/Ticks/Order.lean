import Voronoi.Exponent.Dyadic

/-!
# Integer coordinates on a tree with branching scale sixteen
-/

namespace Voronoi.Ticks

open Finset
open scoped Classical
noncomputable section

variable {x y z a b : ℝ} {i j k l u v q : ℤ} {m n h : ℕ}

def pow16 (i : ℤ) := (16:ℝ)^i
def tick (x : ℝ) := Int.log 16 x

theorem pos (i : ℤ) : 0 < pow16 i := by unfold pow16; positivity

theorem lower (h : 0 < x) : pow16 (tick x) ≤ x := by
  simpa only [pow16,tick,Nat.cast_ofNat] using Int.zpow_log_le_self (by decide : 1 < 16) h

theorem upper (x : ℝ) : x < pow16 (tick x+1) := by
  simpa only [pow16,tick,Nat.cast_ofNat] using Int.lt_zpow_succ_log_self (by decide : 1 < 16) x

theorem strict : StrictMono pow16 :=
  fun _ _ h => zpow_lt_zpow_right₀ (by norm_num) h

theorem grow : Monotone pow16 := strict.monotone

@[simp] theorem le : pow16 i ≤ pow16 j ↔ i ≤ j := strict.le_iff_le

@[simp] theorem lt : pow16 i < pow16 j ↔ i < j := strict.lt_iff_lt

@[simp] theorem one : pow16 0 = 1 := zpow_zero _

@[simp] theorem tick_one : tick 1 = 0 := Int.log_one_right _

@[simp] theorem exact_level (i : ℤ) : tick (pow16 i) = i := by
  simpa only [tick,pow16,Nat.cast_ofNat] using
    (Int.log_zpow (R:=ℝ) (by decide : 1 < 16) i)

theorem add (i j : ℤ) : pow16 (i+j) = pow16 i*pow16 j :=
  zpow_add₀ (by norm_num) _ _

theorem sub (i j : ℤ) : pow16 (i-j) = pow16 i/pow16 j :=
  zpow_sub₀ (by norm_num) _ _

theorem succ (i : ℤ) : pow16 (i+1) = 16*pow16 i := by
  rw [add,mul_comm]
  simp [pow16]

theorem mono (px : 0 < x) (h : x ≤ y) : tick x ≤ tick y := Int.log_mono_right px h

theorem high (h : pow16 i ≤ x) : i ≤ tick x :=
  (exact_level i).symm.trans_le (mono (pos i) h)

theorem low (h : x < pow16 i) (px : 0 < x) : tick x < i :=
  lt.mp ((lower px).trans_lt h)

theorem above (p : 0 < x) (h : i ≤ tick x) : pow16 i ≤ x :=
  (grow h).trans (lower p)

theorem below (h : tick x < i) : x < pow16 i := (upper x).trans_le (grow (by omega))

theorem less (p : 0 < y) (h : tick x < tick y) : x < y := (below h).trans_le (lower p)

theorem shift (i : ℤ) (p : 0 < x) : tick (pow16 i*x) = i+tick x := by
  apply le_antisymm
  · have v := mul_lt_mul_of_pos_left (upper x) (pos i)
    rw [←add,←add_assoc] at v
    have := low v (mul_pos (pos _) p)
    omega
  exact high ((add ..).trans_le (mul_le_mul_of_nonneg_left (lower p) (pos _).le))

end
end Voronoi.Ticks
