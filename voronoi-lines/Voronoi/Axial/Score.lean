import Voronoi.Axial.Station

/-!
# The error at the common station depends on transverse distances
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem power (f : Frame E) (i : Site E) (t ρ s : ℝ) :
    2*i.score (point f t ρ s) =
      2*ρ*view f t (i.atStation s) + ‖s • f.e‖^2 - ‖drift f i s‖^2 + (shift f t ρ s i)^2 := by
  have b := i.power_at (point f t ρ s) s
  rw [point,inner_add_left,real_inner_smul_left,real_inner_comm (i.atStation s),← view_eq] at b
  rw [drift,norm_sub_sq_real,shift,point]
  linarith only [b]

theorem score_eq (f : Frame E) (i j : Site E) (t ρ s : ℝ) :
    2*(i.score (point f t ρ s) - j.score (point f t ρ s)) -
      2*ρ*view f t (gap i j s) =
    (shift f t ρ s i - shift f t ρ s j)*(shift f t ρ s i + shift f t ρ s j) +
      (‖drift f j s‖ - ‖drift f i s‖)*(‖drift f j s‖ + ‖drift f i s‖) := by
  rw [gap,view_sub,mul_sub,power,power]
  ring

def size (f : Frame E) (t ρ s : ℝ) (i j : Site E) :=
  ‖gap i j s‖ + ρ * view f t (i.u-j.u)


namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem pos : 0 < size f t ρ s i j :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos P.pr P.positive)

theorem score :
    |2*(i.score (point f t ρ s) - j.score (point f t ρ s)) - 2*ρ*view f t (gap i j s)| ≤
    16*ε*ρ*t*size f t ρ s i j := by
  rw [score_eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have b := (abs_add_le ..).trans (add_le_add (P.hi.shift_small P.toStrip)
    (P.lo.shift_small P.toStrip))
  have a := mul_le_mul P.span b (abs_nonneg _) (by have := P.positive; have := P.pr; positivity)
  have c := abs_norm_sub_norm_le (drift f j s) (drift f i s)
  rw [difference] at c
  have d := mul_le_mul c (add_le_add (P.lo.drift_small P.toStrip) (P.hi.drift_small P.toStrip))
    (by positivity) (norm_nonneg _)
  unfold size
  linarith only [a,d,mul_nonneg (mul_nonneg (mul_nonneg P.toStrip.pe.le P.pr.le) P.pt.le)
    (norm_nonneg (gap i j s))]

theorem tie (z : i.score (point f t ρ s) = j.score (point f t ρ s)) :
    |view f t (gap i j s)| ≤ 8*ε*t*size f t ρ s i j := by
  have e := P.score
  rw [z,sub_self,mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by linarith only [P.pr] : 0 < 2*ρ)] at e
  apply le_of_mul_le_mul_left _ P.pr
  linarith only [e]

end Pair

end
end Voronoi.Axial
