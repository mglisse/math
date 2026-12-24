import Voronoi.Axial.Score

/-!
# Chords at a common station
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

theorem gap_axis : |inner ℝ (gap i j s) f.e| ≤ η*‖gap i j s‖ + 9*ε*ρ*view f t (i.u-j.u) := by
  have ident : inner ℝ (gap i j s) f.e =
      inner ℝ (gap i j s) (f.e-i.u) - s*inner ℝ (i.u-j.u) f.e +
        inner ℝ (i.u-j.u) (drift f j s) := by
    have a : inner ℝ i.u (i.atStation s) = s := i.station_at s
    have b : inner ℝ j.u (j.atStation s) = s := j.station_at s
    rw [inner_sub_right,real_inner_comm i.u,drift,inner_sub_right,real_inner_smul_right,
      inner_sub_left i.u j.u (j.atStation s),gap,inner_sub_right i.u,a,b]
    ring
  have u := abs_real_inner_le_norm (gap i j s) (f.e-i.u)
  rw [norm_sub_rev f.e] at u
  have v := mul_le_mul_of_nonneg_left P.axis (abs_nonneg s)
  have w := mul_le_mul_of_nonneg_right P.narrow (norm_nonneg (i.u-j.u))
  have g := mul_le_mul_of_nonneg_left P.spread (mul_pos P.toStrip.pe P.pr).le
  have a := (abs_real_inner_le_norm (i.u-j.u) (drift f j s)).trans
    (mul_le_mul_of_nonneg_left (P.lo.drift_small P.toStrip) (norm_nonneg _))
  rw [ident]
  refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul]
  linarith only [v,w,g,a,u,mul_le_mul_of_nonneg_left P.hi.near (norm_nonneg (gap i j s))]

theorem gap_small : |inner ℝ (gap i j s) f.e| ≤ 9*ε*size f t ρ s i j := by
  unfold size
  linarith only [P.gap_axis,mul_le_mul_of_nonneg_right P.small (norm_nonneg (gap i j s)),
    mul_nonneg P.toStrip.pe.le (norm_nonneg (gap i j s))]

theorem difference :
    ‖chord f t ρ s i j - (gap i j s + (ρ*view f t (i.u-j.u)) • f.e)‖ ≤
      17*ε*ρ*view f t (i.u-j.u) := by
  have ident : chord f t ρ s i j - (gap i j s + (ρ*view f t (i.u-j.u)) • f.e) =
      (shift f t ρ s i - shift f t ρ s j) • (i.u-f.e) +
      (shift f t ρ s i - shift f t ρ s j - ρ*view f t (i.u-j.u)) • f.e +
      shift f t ρ s j • (i.u-j.u) := by
    unfold chord gap shift Site.foot Site.atStation
    module
  rw [ident]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,f.norme,mul_one]
  have v := mul_le_mul P.span (P.hi.near.trans P.small) (norm_nonneg _)
      (by have := P.positive; have := P.pr; positivity)
  have w := mul_le_mul_of_nonneg_right (P.lo.shift_small P.toStrip) (norm_nonneg (i.u-j.u))
  linarith only [P.shift_error,v,w,mul_le_mul_of_nonneg_left P.spread (mul_pos P.toStrip.pe P.pr).le]

theorem diff_size :
    ‖chord f t ρ s i j - (gap i j s + (ρ*view f t (i.u-j.u)) • f.e)‖ ≤
      17*ε*size f t ρ s i j := by
  unfold size
  linarith only [P.difference,mul_nonneg P.toStrip.pe.le (norm_nonneg (gap i j s))]

theorem axial :
    |inner ℝ (chord f t ρ s i j) f.e - ρ*view f t (i.u-j.u)| ≤
      η*‖gap i j s‖ + 26*ε*ρ*view f t (i.u-j.u) := by
  have h := abs_real_inner_le_norm
    (chord f t ρ s i j - (gap i j s + (ρ*view f t (i.u-j.u)) • f.e)) f.e
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,f.ee,f.norme,mul_one,mul_one] at h
  have b := h.trans P.difference
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp b).1,(abs_le.mp P.gap_axis).1],
    by linarith only [(abs_le.mp b).2,(abs_le.mp P.gap_axis).2]⟩

theorem lower : size f t ρ s i j ≤ 4*‖chord f t ρ s i j‖ := by
  have a := abs_real_inner_le_norm (chord f t ρ s i j) f.e
  rw [f.norme,mul_one] at a
  have b := norm_le_norm_sub_add (gap i j s + (ρ*view f t (i.u-j.u)) • f.e) (chord f t ρ s i j)
  rw [norm_sub_rev] at b
  have d := norm_le_norm_sub_add (gap i j s) (-((ρ*view f t (i.u-j.u)) • f.e))
  rw [sub_neg_eq_add,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos P.pr P.positive),
    f.norme,mul_one] at d
  have g := mul_le_mul_of_nonneg_right P.tiny P.pos.le
  have z := P.pos
  have v := P.diff_size
  unfold size at g z v ⊢
  linarith only [a,le_abs_self (inner ℝ (chord f t ρ s i j) f.e),b,d,g,z,v,(abs_le.mp P.axial).1,
    mul_le_mul_of_nonneg_right P.small (norm_nonneg (gap i j s)),
    mul_nonneg P.toStrip.pe.le (norm_nonneg (gap i j s))]

end Pair

end
end Voronoi.Axial
