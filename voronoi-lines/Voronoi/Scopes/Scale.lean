import Voronoi.Scopes.Bin
import Voronoi.Anchors.Grid

/-!
# Choosing nested spatial cells for multiplicative ranges
-/

namespace Voronoi.Scopes

open Finset Exponent Exponent.Nearest Precision
open scoped Classical
noncomputable section

variable {ι : Type} {m n K : ℕ} {x y : ℝ} {a b : ℤ}
open Exponent.Spatial Anchors
variable {E : Type} [MetricSpace E] {S : Finset E} {f : Grid S}
variable {X : ι → E} {ρ R : ι → ℝ} {i j : ι} {A : Finset ι} {D : ℕ}

theorem scale_exists (f : Grid S) (x : ℝ) : ∃ t, x ≤ f.scale t := by
  obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (x/f.scale 0) (by norm_num : (1:ℝ) < 16)
  have e : f.scale t = 16^t*f.scale 0 := by
    clear h
    induction t with
    | zero => simp
    | succ t ih => rw [f.step,ih,pow_succ']; ring
  exact ⟨t,by rw [e]; exact ((div_lt_iff₀ (f.pos 0)).mp h).le⟩

def zoomAt (f : Grid S) (x : ℝ) := Nat.find (scale_exists f x)

theorem minimum (f : Grid S) (x : ℝ) : x ≤ f.scale (zoomAt f x) :=
  Nat.find_spec (scale_exists f x)

theorem zoom_mono (f : Grid S) : Monotone (zoomAt f) :=
  fun _ _ g => Nat.find_min' _ (g.trans (minimum _ _))

theorem maximum (g : f.scale 0 ≤ x) : f.scale (zoomAt f x) ≤ 16*x := by
  have p := f.pos 0
  cases e : zoomAt f x with
  | zero => linarith
  | succ t =>
    rw [f.step]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (Nat.find_min (scale_exists f x)
      (show t < zoomAt f x from e.symm ▸ Nat.lt_succ_self _))) (by norm_num)

def side (K m : ℕ) (x : ℝ) := ceiling m^K * base m (bin m x+1)
def level (f : Grid S) (K m : ℕ) (x : ℝ) := zoomAt f (side K m x)

theorem side_pos (K m : ℕ) (x : ℝ) : 0 < side K m x :=
  mul_pos (pow_pos (zero_lt_one.trans_le (one_le_ceiling _)) _) (base_pos _ _)

theorem level_same (f : Grid S) (K : ℕ) (e : bin m x = bin m y) :
    level f K m x = level f K m y := by unfold level side; rw [e]

theorem ceil_mono : Monotone ceiling := by
  intro i j h
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem level_mono (f : Grid S) (K : ℕ) (l : m ≤ n) (x : ℝ) :
    level f K m x ≤ level f K n x :=
  zoom_mono _ (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one_le_ceiling _))
    (ceil_mono l) _) (last_mono l _) (base_pos _ _).le
      (pow_nonneg (zero_le_one.trans (one_le_ceiling _)) _))

theorem low (f : Grid S) (K m : ℕ) (x : ℝ) :
    ceiling m^K*x ≤ f.scale (level f K m x) :=
  (mul_le_mul_of_nonneg_left (hi m x).le
    (pow_nonneg (zero_le_one.trans (one_le_ceiling _)) K)).trans (minimum _ _)

theorem high (g : f.scale 0 ≤ x) (K m : ℕ) :
    f.scale (level f K m x) ≤ 16*(ceiling m^(K+1)*x) := by
  have p := (f.pos 0).trans_le g
  have a : x ≤ side K m x := (hi m x).le.trans
    (le_mul_of_one_le_left (base_pos _ _).le (one_le_pow₀ (one_le_ceiling _)))
  refine (maximum (g.trans a)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [side,pow_succ,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans (one_le_ceiling _)) _)
  have e : base m (bin m x+1) = ceiling m * base m (bin m x) := by
    simpa only [Nat.cast_one,pow_one] using shift m 1 (bin m x)
  rw [e]
  exact mul_le_mul_of_nonneg_left (lo _ p) (zero_le_one.trans (one_le_ceiling _))

end
end Voronoi.Scopes
