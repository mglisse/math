import Voronoi.Axial.View

/-!
# Station differences in a long strip
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem difference (f : Frame E) (i j : Site E) (s : ℝ) :
    drift f j s - drift f i s = gap i j s := by
  rw [drift,drift,sub_sub_sub_cancel_left,gap]

theorem shift_eq (f : Frame E) (i : Site E) (t ρ s : ℝ) :
    shift f t ρ s i = ρ * view f t i.u + inner ℝ i.u (drift f i s) := by
  rw [shift,point,Site.station,inner_add_right,real_inner_smul_right,
    view_eq,drift,inner_sub_right,show inner ℝ i.u (i.atStation s) = s from i.station_at _]
  ring

theorem shift_gap (f : Frame E) (i j : Site E) (t ρ s : ℝ) :
    shift f t ρ s i - shift f t ρ s j - ρ * view f t (i.u-j.u) =
      s * inner ℝ (i.u-j.u) f.e := by
  simp only [shift,Site.station,point,inner_add_right,real_inner_smul_right,view_eq,
    inner_sub_left]
  ring

namespace Close
variable (C₀ : Close f t ρ η ε i) (S : Strip t ρ s η ε)
include C₀ S

theorem drift_small : ‖drift f i s‖ ≤ 2*ε*ρ*t := by
  have v := mul_le_mul_of_nonneg_left C₀.near (abs_nonneg s)
  rw [show drift f i s = -(s • (i.u-f.e)) - i.p by unfold drift Site.atStation; module]
  apply le_trans (norm_sub_le ..)
  rw [norm_neg,norm_smul,Real.norm_eq_abs]
  linarith only [v,C₀.offset,S.narrow]

theorem shift_small : |shift f t ρ s i| ≤ 4*ε*ρ*t := by
  have y := mul_le_mul_of_nonneg_left (C₀.thin S.small).horizontal S.pt.le
  have w : |view f t i.u| ≤ 2*ε*t := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos S.pt]
    linarith only [C₀.tilt,y]
  rw [shift_eq]
  refine (abs_add_le ..).trans ?_
  have b := abs_real_inner_le_norm i.u (drift f i s)
  rw [i.unit,one_mul] at b
  rw [abs_mul,abs_of_pos S.pr]
  linarith only [C₀.drift_small S,b,mul_le_mul_of_nonneg_left w S.pr.le]

theorem foot : ‖i.foot (point f t ρ s) - s • f.e‖ ≤ 6*ε*ρ*t := by
  rw [show i.foot (point f t ρ s) - s • f.e =
    shift f t ρ s i • i.u - drift f i s by unfold Site.foot shift drift Site.atStation; module]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,i.unit,mul_one]
  linarith only [C₀.drift_small S,C₀.shift_small S]

end Close

namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem shift_error :
    |shift f t ρ s i - shift f t ρ s j - ρ*view f t (i.u-j.u)| ≤
      3*ε*ρ*view f t (i.u-j.u) := by
  rw [shift_gap,abs_mul]
  have z := mul_le_mul_of_nonneg_left P.axis (abs_nonneg s)
  have w := mul_le_mul_of_nonneg_right P.narrow (norm_nonneg (i.u-j.u))
  linarith only [z,w,mul_le_mul_of_nonneg_left P.spread (mul_pos P.toStrip.pe P.pr).le]

theorem span : |shift f t ρ s i - shift f t ρ s j| ≤ 2*ρ*view f t (i.u-j.u) := by
  have u := abs_sub (shift f t ρ s i - shift f t ρ s j - ρ*view f t (i.u-j.u))
    (-(ρ*view f t (i.u-j.u)))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_of_pos (mul_pos P.pr P.positive)] at u
  linarith only [u,P.shift_error,mul_le_mul_of_nonneg_right P.tiny (mul_pos P.pr P.positive).le,
    mul_pos P.pr P.positive]

end Pair

end
end Voronoi.Axial
