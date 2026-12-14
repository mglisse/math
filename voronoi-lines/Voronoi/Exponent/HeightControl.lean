import Voronoi.Exponent.PowerBand

/-!
# Comparing heights with one distant supporter

A later small foot and an earlier distant one need not have the same
roles as the tested labels. Their wins in the full sample suffice.
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N M X Y : E} {i j : Finset S.label} {x y : S.label}
variable {α β K H C t d r δ η ε θ γ μ : ℝ} {q n b : ℕ}

variable {o : Finset S.label}

namespace Prepared

variable (a : Prepared S N α θ o)
include a

theorem best (hi : i ∈ S.M) (hx : x ∈ i) :
    (S.L x).score (S.X i) ≤ 10*(α*S.d i)^2 := by
  obtain ⟨y,hy,b⟩ := a.near i hi
  have p := (norm_nonneg _).trans b
  have f : |inner ℝ (S.W N i) (h N (S.Q i y))| ≤ (α*S.d i)*(α*S.d i) :=
    (horizontal_dot a.unit _ _).trans (mul_le_mul (a.hor i hi) b (norm_nonneg _) p)
  have z := mul_le_mul (a.height _ hi).2 (a.near_alt hi hy b)
    (abs_nonneg _) (by norm_num)
  rw [(S.s.mark _ hi).wins.tie hx hy]
  linarith only [a.power i y,(abs_le.mp f).2,z,sq_nonneg ‖S.Q i y‖,
    mul_le_mul_of_nonneg_left (le_abs_self (Height.z N (S.Q i y))) (a.alt_pos hi).le]

theorem cross (hi : i ∈ S.M) (hx : x ∈ i) :
    |inner ℝ (S.W N i) (h N (S.Q i x))| ≤ (S.d i)^2/50 := by
  have p := S.positive_d i hi
  exact (horizontal_dot a.unit _ _).trans ((mul_le_mul ((a.hor i hi).trans (a.short hi))
    (a.foot hi hx) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem altitude (hi : i ∈ S.M) (hx : x ∈ i) : |z N (S.Q i x)| ≤ 5*(S.d i)^2 := by
  have p := S.positive_d i hi
  have d := sq_nonneg (S.d i)
  have cap := mul_le_mul_of_nonneg_right (a.height _ hi).1 d
  rw [← mul_le_mul_iff_right₀ (a.alt_pos hi),← abs_of_pos (a.alt_pos hi),← abs_mul,
    abs_of_pos (a.alt_pos hi)]
  apply abs_le.mpr
  constructor
  · linarith only [a.nonneg hi hx,a.power i x,(abs_le.mp (a.cross hi hx)).2,
      sq_nonneg ‖S.Q i x‖,cap,d]
  · linarith only [a.best hi hx,a.power i x,(abs_le.mp (a.cross hi hx)).1,
      pow_le_pow_left₀ (norm_nonneg _) (a.foot hi hx) 2,
      pow_le_pow_left₀ (mul_pos a.pos p).le (a.short hi) 2,cap,d]

theorem distant (hi : i ∈ S.M) :
    ∃ x ∈ i, (S.d i)^2/32 ≤ z N (S.Q i x) := by
  obtain ⟨x,hx,far⟩ := Sample.far hi
  refine ⟨x,hx,?_⟩
  apply (mul_le_mul_iff_right₀ (a.alt_pos hi)).mp
  linarith only [a.nonneg hi hx,a.power i x,(abs_le.mp (a.cross hi hx)).2,
    pow_le_pow_left₀ (half_pos (S.positive_d _ hi)).le far 2,
    mul_le_mul_of_nonneg_right (a.height _ hi).2 (sq_nonneg (S.d i)),sq_nonneg (S.d i)]

theorem height_control (hi : i ∈ S.M) (hj : j ∈ S.M) (hy : y ∈ j)
    (short : ‖S.Q j y‖ ≤ S.d i) (low : z N (S.Q j y) ≤ (S.d i)^2/100) :
    (S.Z N j-S.Z N i)*S.d i ≤ 150*‖S.W N j-S.W N i‖ := by
  have pi := S.positive_d _ hi
  rcases le_total (S.Z N j) (S.Z N i) with e|e
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) pi.le).trans (by positivity)
  obtain ⟨x,hx,far⟩ := a.distant hi
  have h : inner ℝ (S.X j-S.X i) (S.Q i x-S.Q j y) ≤ 0 :=
    pressure ((S.s.mark _ hi).wins.win hx y) ((S.s.mark _ hj).wins.win hy x)
  rw [dot a.unit,map_sub (z N),map_sub (z N),map_sub (Height.h N)] at h
  have cap : ‖S.Q i x-S.Q j y‖ ≤ 3*S.d i :=
    (norm_sub_le _ _).trans (by linarith only [a.foot hi hx,short])
  have g : (S.d i)^2/50 ≤ z N (S.Q i x)-z N (S.Q j y) :=
    by linarith only [low,far,sq_nonneg (S.d i)]
  have l := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr e)
  have w := (horizontal_dot a.unit (S.X j-S.X i) (S.Q i x-S.Q j y)).trans
    (mul_le_mul_of_nonneg_left cap (norm_nonneg _))
  rw [map_sub] at w
  apply (mul_le_mul_iff_left₀ pi).mp
  unfold Sample.Z Sample.W at *
  linarith only [h,l,(abs_le.mp w).1]

end Prepared
end Voronoi.Exponent.NearFoot
