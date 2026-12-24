import Voronoi.Flight.Condition

/-!
# The lengths in the comparison at one revisited contact
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

def scale (K : ℝ) := 16*K^3

theorem scale_one (k : 1 ≤ K) : 1 ≤ scale K := by
  unfold scale
  linarith only [show 1 ≤ K^3 from one_le_pow₀ k]

structure Comparison (K T L r R d h σ δ s D A : ℝ) : Prop where
  large : 1 ≤ K
  unit : 0 < L
  window : T = scale K*L
  start : 0 < r
  size : 0 < d
  width : 0 ≤ h
  angle : σ ∈ Set.Icc (0:ℝ) 1
  change : 0 ≤ δ
  later : 100000000*K*r ≤ R
  cap : 1000*r*δ ≤ L
  travel : |s| ≤ L
  gap : T*σ ≤ K*d
  slack : T*h*r ≤ K*R*d^2
  arm : d = K*D
  time : A*r = R*D

namespace Comparison
variable (v : Comparison K T L r R d h σ δ s D A)
include v

theorem kp : 0 < K := by linarith only [v.large]
theorem dp : 0 < D := pos_of_mul_pos_right (v.arm ▸ v.size : 0 < K*D) v.kp.le

theorem rp : 0 < R :=
  (show 0 < 100000000*K*r from mul_pos (mul_pos (by norm_num) v.kp) v.start).trans_le v.later

theorem gain : 100000000*d ≤ A := by
  apply le_of_mul_le_mul_right _ v.start
  rw [v.time,v.arm]
  linarith only [mul_le_mul_of_nonneg_right v.later v.dp.le]

theorem parallel : L*σ ≤ D := by
  have g := v.gap
  rw [v.window,scale,v.arm] at g
  apply le_of_mul_le_mul_left _ (pow_pos v.kp 2)
  have f := mul_le_mul_of_nonneg_right v.large (mul_nonneg (sq_nonneg K)
    (mul_nonneg v.unit.le v.angle.1))
  linarith only [g,f,mul_nonneg (sq_nonneg K) (mul_nonneg v.unit.le v.angle.1)]

theorem tilt : 16*r*δ*σ ≤ D := by
  linarith only [mul_le_mul_of_nonneg_right v.cap v.angle.1,v.parallel,v.dp]

theorem turn : 1024*R*δ*h ≤ A^2 := by
  have g := v.slack
  rw [v.window,scale,v.arm] at g
  have a : 16*L*h*r ≤ R*D^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos v.kp 3)
    linarith only [g]
  have b := mul_le_mul_of_nonneg_right v.cap (mul_nonneg v.width v.start.le)
  have e : 1024*r^2*δ*h ≤ R*D^2 := by
    linarith only [a,b,mul_nonneg v.rp.le (sq_nonneg D)]
  apply le_of_mul_le_mul_right _ (pow_pos v.start 2)
  rw [← mul_pow,v.time]
  linarith only [mul_le_mul_of_nonneg_left e v.rp.le]

theorem sign : 64*σ^2*|s| ≤ A := by
  have e := mul_le_mul_of_nonneg_right v.travel v.angle.1
  have w := mul_le_mul_of_nonneg_right v.angle.2 (mul_nonneg v.angle.1 (abs_nonneg s))
  have b := mul_le_mul_of_nonneg_right v.large v.dp.le
  linarith only [e,w,v.parallel,b,v.arm,v.gain,v.dp]

end Comparison

end
end Voronoi.Flight
