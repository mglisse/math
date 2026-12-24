import Voronoi.Axial.Model

/-!
# Comparing two projected intersections independently of the choice of station
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- The numerator of the difference of the two stations where projected
lines intersect. The quadratic may vanish identically. -/
def det (f : Frame E) (t : ℝ) (p u q v : E) :=
  view f t p * view f t v - view f t q * view f t u

/-- Derivative of the numerator with respect to the viewing slope. -/
def rate (f : Frame E) (t : ℝ) (p u q v : E) :=
  inner ℝ p f.T * view f t v - inner ℝ q f.T * view f t u +
    (view f t p * inner ℝ v f.T - view f t q * inner ℝ u f.T)

def Regular (f : Frame E) (t : ℝ) (p u q v : E) := t * |rate f t p u q v| ≤ 8*|det f t p u q v|

def Control (f : Frame E) (t : ℝ) (i j k l : Site E) :=
  Regular f t (i.p-j.p) (i.u-j.u) (k.p-l.p) (k.u-l.u)

theorem Regular.move (h : Regular f t p u q v) (s : ℝ) :
    Regular f t (p+s • u) u (q+s • v) v := by
  have a : rate f t (p+s • u) u (q+s • v) v = rate f t p u q v := by
    simp only [rate,view_move,inner_add_left,real_inner_smul_left]
    ring
  have b : det f t (p+s • u) u (q+s • v) v = det f t p u q v := by
    simp only [det,view_move]
    ring
  rwa [Regular,a,b]

theorem Regular.estimate (h : Regular f t p u q v)
    (pt : 0 < t) (du : 0 < view f t u) (dv : 0 < view f t v)
    (su : t * ‖u‖ ≤ 3 * view f t u) (sv : t * ‖v‖ ≤ 3 * view f t v) :
    t*|inner ℝ p f.T * view f t v - inner ℝ q f.T * view f t u| ≤
      11 * (|view f t p| * view f t v + |view f t q| * view f t u) := by
  have a := abs_sub (rate f t p u q v)
    (view f t p * inner ℝ v f.T - view f t q * inner ℝ u f.T)
  unfold rate at a
  rw [add_sub_cancel_right] at a
  have b := abs_sub (view f t p * inner ℝ v f.T) (view f t q * inner ℝ u f.T)
  have c := abs_sub (view f t p * view f t v) (view f t q * view f t u)
  rw [abs_mul,abs_mul] at b
  rw [abs_mul,abs_mul,abs_of_pos du,abs_of_pos dv] at c
  have w (z : E) : t*|inner ℝ z f.T| ≤ t*‖z‖ := by
    apply mul_le_mul_of_nonneg_left _ pt.le
    simpa only [f.normT,mul_one] using abs_real_inner_le_norm z f.T
  unfold Regular det rate at h
  linarith only [h,c,mul_le_mul_of_nonneg_left a pt.le,mul_le_mul_of_nonneg_left b pt.le,
    mul_le_mul_of_nonneg_left ((w u).trans su) (abs_nonneg (view f t q)),
    mul_le_mul_of_nonneg_left ((w v).trans sv) (abs_nonneg (view f t p))]

theorem Control.at_tie (h : Control f t i j k l)
    (P : Pair f t ρ s η ε i j) (Q : Pair f t ρ s η ε k l)
    (a : i.score (point f t ρ s) = j.score (point f t ρ s))
    (b : k.score (point f t ρ s) = l.score (point f t ρ s)) :
    |inner ℝ (gap i j s) f.T * view f t (k.u-l.u) -
      inner ℝ (gap k l s) f.T * view f t (i.u-j.u)| ≤
      88 * ε * (size f t ρ s i j * view f t (k.u-l.u) + size f t ρ s k l * view f t (i.u-j.u)) := by
  have r : Regular f t (gap i j s) (i.u-j.u) (gap k l s) (k.u-l.u) := by
    rw [gap_eq,gap_eq]
    exact Regular.move h s
  apply le_of_mul_le_mul_left _ P.pt
  linarith only [r.estimate P.pt P.positive Q.positive P.spread Q.spread,
    mul_le_mul_of_nonneg_right (P.tie a) Q.positive.le,
    mul_le_mul_of_nonneg_right (Q.tie b) P.positive.le]

end
end Voronoi.Axial
