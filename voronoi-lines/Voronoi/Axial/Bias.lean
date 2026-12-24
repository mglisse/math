import Voronoi.Axial.Chord

/-!
# Controlling the offset from opposite signs
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l : Site E}
variable {u v w p q z X Y Z U V : E}
variable {a b c d e g h m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

namespace Pair
variable (P : Pair f t ρ s η ε i j)
include P

theorem offset (st : f.Stable (i.p-j.p) t) :
    t*‖i.p-j.p‖ ≤ 3*|view f t (i.p-j.p)| + 12*ε*ρ*t*view f t (i.u-j.u) := by
  have b := Angular.dp_e (i:=i) (t:=ε*t/η) (σ:=η) (f:=f) (j:=j)
    ⟨P.lo.near,by rw [mul_div_cancel₀ _ P.ph.ne']; exact P.lo.tilt⟩
  have a := st.resolve (x:=0) P.pt.le P.ht (by rw [abs_zero]; exact half_pos P.pt |>.le)
  rw [← view_eq] at a
  have u := mul_le_mul_of_nonneg_left P.hi.offset (norm_nonneg (i.u-j.u))
  have v := mul_le_mul_of_nonneg_left P.spread (mul_pos P.toStrip.pe P.pr).le
  have w : |inner ℝ (i.p-j.p) f.e| ≤ η*‖i.p-j.p‖ + 3*ε*ρ*view f t (i.u-j.u) := by
    linarith only [b,u,v]
  have y := mul_le_mul_of_nonneg_right (P.small.trans P.tiny)
    (mul_nonneg P.pt.le (norm_nonneg (i.p-j.p)))
  linarith only [a,mul_le_mul_of_nonneg_left w P.pt.le,y,mul_nonneg P.pt.le (norm_nonneg (i.p-j.p)),
    abs_nonneg (view f t (i.p-j.p)),mul_pos (mul_pos (mul_pos P.toStrip.pe P.pr) P.pt) P.positive]

theorem length :
    η * size f t ρ s i j ≤ η*‖i.p-j.p‖ + 4*ε*ρ*view f t (i.u-j.u) := by
  have h := norm_add_le (i.p-j.p) (s • (i.u-j.u))
  rw [norm_smul,Real.norm_eq_abs] at h
  rw [size,gap_eq]
  linarith only [mul_le_mul_of_nonneg_left h P.ph.le,
    mul_le_mul_of_nonneg_right P.narrow (norm_nonneg (i.u-j.u)),
    mul_le_mul_of_nonneg_left P.spread (mul_pos P.toStrip.pe P.pr).le,
    mul_le_mul_of_nonneg_right P.small (mul_pos P.pr P.positive).le]

theorem affine :
    |η*(i.score (point f t ρ s) - j.score (point f t ρ s)) -
      ρ*(η*view f t (i.p-j.p) + η*s*view f t (i.u-j.u))| ≤
      8*ε*ρ*t*(η*‖i.p-j.p‖ + 4*ε*ρ*view f t (i.u-j.u)) := by
  have h := P.score
  rw [gap_eq,view_move] at h
  have e := mul_le_mul_of_nonneg_left P.length (mul_pos (mul_pos P.toStrip.pe P.pr) P.pt).le
  have u := mul_le_mul_of_nonneg_left (abs_le.mp h).1 P.ph.le
  have v := mul_le_mul_of_nonneg_left (abs_le.mp h).2 P.ph.le
  exact abs_le.mpr ⟨by linarith only [e,u],by linarith only [e,v]⟩

theorem bias (up : ρ ≤ R) :
    |η*(i.score (point f t ρ s) - j.score (point f t ρ s)) - ρ*(η*view f t (i.p-j.p))| ≤
      ρ*(8*ε*t*(η*‖i.p-j.p‖) + 2*ε*R*t*view f t (i.u-j.u)) := by
  have a := P.affine
  have h : |η*s*view f t (i.u-j.u)| ≤ ε*ρ*t*view f t (i.u-j.u) := by
    rw [abs_mul,abs_mul,abs_of_pos P.positive,abs_of_pos P.ph]
    exact mul_le_mul_of_nonneg_right P.narrow P.positive.le
  have v := mul_pos (mul_pos (mul_pos P.toStrip.pe P.pr) P.pt) P.positive
  have w := mul_le_mul_of_nonneg_right P.tiny (mul_pos P.pr v).le
  have a₀ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 P.pr.le
  have a₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 P.pr.le
  have k := mul_le_mul_of_nonneg_right up v.le
  exact abs_le.mpr ⟨by linarith only [w,k,a₀,(abs_le.mp a).1,mul_pos P.pr v],
    by linarith only [w,k,a₁,(abs_le.mp a).2,mul_pos P.pr v]⟩

theorem bracket (up : ρ ≤ R) (Q : Pair f t r y η ε i j) (uq : r ≤ R)
    (hi : j.score (point f t ρ s) ≤ i.score (point f t ρ s))
    (lo : i.score (point f t r y) ≤ j.score (point f t r y)) :
    η*|view f t (i.p-j.p)| ≤ 8*ε*t*(η*‖i.p-j.p‖) + 2*ε*R*t*view f t (i.u-j.u) := by
  rw [← abs_of_pos P.ph,← abs_mul,abs_of_pos P.ph]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ P.pr
    linarith only [(abs_le.mp (P.bias up)).2,mul_le_mul_of_nonneg_left hi P.ph.le]
  · apply le_of_mul_le_mul_left _ Q.pr
    linarith only [(abs_le.mp (Q.bias uq)).1,mul_le_mul_of_nonneg_left lo Q.ph.le]

end Pair

end
end Voronoi.Axial
