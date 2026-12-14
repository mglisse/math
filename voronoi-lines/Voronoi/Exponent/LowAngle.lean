import Voronoi.Exponent.LowBase
import Voronoi.Exponent.Axes

/-!
# The reference angle at the lower end of the height interval

The reference chord and normals are entirely horizontal. Vertical
errors enter as a product of the two small coordinates in (27).
-/

namespace Voronoi.Exponent.Tall

open Height Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y Q M R : E} {i j : Site E} {H K P ξ γ J t : ℝ} {u : Units E}

noncomputable def axis (N X : E) (i : Site E) := h N (i.foot X)
noncomputable def rad (N X : E) (i : Site E) := h N X-axis N X i

theorem rad_hor (un : ‖N‖ = 1) (X : E) (i : Site E) : z N (rad N X i) = 0 := by
  rw [rad,axis,map_sub,right un,right un,sub_zero]

theorem Low.margin (l : Low u X H K ξ)
    (d : Data u.s.N i u.base H K) (e : Data u.s.N j u.base H K)
    (tie : i.score X = j.score X)
    (big : 4*ξ ≤ ‖axis u.s.N X i-axis u.s.N X j‖) :
    ‖axis u.s.N X i-axis u.s.N X j‖^2/4 ≤
      |inner ℝ (axis u.s.N X i-axis u.s.N X j) (rad u.s.N X i)| := by
  obtain ⟨a,b⟩ := l.vertical d
  have c := (l.vertical e).1
  have cross : |(z u.s.N (i.foot X)-z u.s.N (j.foot X))*(z u.s.N X-z u.s.N (i.foot X))|
      ≤ 2*ξ*ξ := by
    have eq : (z u.s.N (i.foot X)-z u.s.N (j.foot X))*(z u.s.N X-z u.s.N (i.foot X)) =
        (u.A*(z u.s.N (i.foot X)-u.base)-u.A*(z u.s.N (j.foot X)-u.base))*
          ((z u.s.N X-z u.s.N (i.foot X))/u.A) := by
      have := u.pa
      field_simp
      ring
    rw [eq,abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith only [a,c])) b (abs_nonneg _)
      (by linarith only [(abs_nonneg _).trans a])
  have t := i.tie_dot j X tie
  rw [dot u.s.unit,Site.residual,map_sub,map_sub,map_sub,map_sub] at t
  have norm := h_bound u.s.unit (i.foot X-j.foot X)
  rw [map_sub] at norm
  unfold rad axis at *
  apply le_trans _ (neg_le_abs _)
  linarith only [t,sq_nonneg ξ,(abs_le.mp cross).1,pow_le_pow_left₀ (norm_nonneg _) norm 2,
    pow_le_pow_left₀ (by linarith only [(abs_nonneg _).trans a]) big 2]

structure Bounds (K γ J : ℝ) : Prop where
  big : 2 ≤ J
  sep : 1/J ≤ γ
  angle : (2/J)*(2*K) ≤ γ/4

theorem bounds (K : ℝ) (pg : 0 < γ) : ∃ J, Bounds K γ J := by
  let J := max 2 (max (1/γ) (16*K/γ))
  have b : 2 ≤ J := le_max_left _ _
  have pj : 0 < J := by linarith only [b]
  have low : 1/γ ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have mar : 16*K/γ ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨J,b,?_,?_⟩
  · rw [div_le_iff₀ pj,mul_comm]
    exact (div_le_iff₀ pg).mp low
  · rw [div_mul_eq_mul_div,div_le_iff₀ pj]
    linarith only [(div_le_iff₀ pg).mp mar]

theorem Bounds.angle_bound (b : Bounds K γ J) (sep : γ ≤ ‖M‖)
    (size : ‖R‖ ≤ 2*K) (margin : ‖M‖^2/4 ≤ |inner ℝ M R|) :
    2/J ≤ |inner ℝ (Frame.direction M) (Frame.direction R)| := by
  have p : 0 < J := by linarith only [b.big]
  have pm := (one_div_pos.mpr p).trans_le (b.sep.trans sep)
  have pr : 0 < ‖R‖ := by
    by_contra! h
    rw [norm_eq_zero.mp (h.antisymm (norm_nonneg _)),inner_zero_right,abs_zero] at margin
    linarith only [margin,sq_pos_of_pos pm]
  rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pm),abs_of_pos (inv_pos.mpr pr),
    ← div_eq_inv_mul,← div_eq_inv_mul,le_div_iff₀ pm,le_div_iff₀ pr]
  have v := (mul_le_mul_of_nonneg_left size (show 0 ≤ 2/J by positivity)).trans b.angle
  linarith only [margin,mul_le_mul_of_nonneg_right v pm.le,
    mul_le_mul_of_nonneg_right sep pm.le]

end Voronoi.Exponent.Tall
