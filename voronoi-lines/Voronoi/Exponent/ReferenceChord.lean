import Voronoi.Exponent.ChartContacts

/-!
# Uniform reference angles at a marked center

The true chord contracts by P. Its squared length controls the angle
made by the uncontracted chord with each of the endpoint residuals.
-/

namespace Voronoi.Exponent.Local

open Set Finset Count Nearest

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {q n D : ℕ} {G : TestGraph S q} {K ξ r κ : ℝ}
variable {s : Scale E} {O T P U Q R B : E} {f : Frame E} {δ γ σ η ε u b d μ : ℝ}
variable {A : Annuli n κ} {i j : Finset S.label} {x y : S.label}

variable {J : ℝ}

structure Margin (K γ J : ℝ) : Prop where
  big : K ≤ J
  sep : 1/J ≤ γ
  angle : (2/J)*(2*K)*K ≤ γ^2/2

theorem margin (K : ℝ) (pk : 0 < K) (pg : 0 < γ) : ∃ J, Margin K γ J := by
  let J := max K (max (1/γ) (8*K^2/γ^2))
  have b : K ≤ J := le_max_left _ _
  have pj := pk.trans_le b
  have low : 1/γ ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have mar : 8*K^2/γ^2 ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨J,b,?_,?_⟩
  · rw [div_le_iff₀ pj,mul_comm]
    exact (div_le_iff₀ pg).mp low
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ pj]
    linarith only [(div_le_iff₀ (sq_pos_of_pos pg)).mp mar]

namespace ContactBounds

theorem pos (c : ContactBounds S s B K i) : 0 < K := zero_lt_one.trans_le c.big

theorem res_pos (c : ContactBounds S s B K i) (hx : x ∈ i) : 0 < ‖S.res s i x‖ :=
  (one_div_pos.mpr c.pos).trans_le (c.low x hx)

theorem chord_bound (c : ContactBounds S s B K i) (hx : x ∈ i) (hy : y ∈ i) :
    ‖S.grad s i x-S.grad s i y‖ ≤ 2*K := by
  rw [← sub_sub_sub_cancel_right _ _ B,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (c.grad x hx) (c.grad y hy))

theorem angle (c : ContactBounds S s B K i) (hx : x ∈ i) (hy : y ∈ i)
    (m : Margin K γ J) (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    2/J ≤ |inner ℝ (Frame.direction (S.grad s i x-S.grad s i y))
      (Frame.direction (S.res s i x))| := by
  have pj := c.pos.trans_le m.big
  have pg := (one_div_pos.mpr pj).trans_le m.sep
  have pm := (pg.trans_le size).trans_le (s.contract _)
  have pr := c.res_pos hx
  rw [Frame.direction,Frame.direction,real_inner_smul_left,real_inner_smul_right,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pm),abs_of_pos (inv_pos.mpr pr),
    ← div_eq_inv_mul,← div_eq_inv_mul,le_div_iff₀ pm,le_div_iff₀ pr,
    Sample.chord s c.mem hx hy,neg_div,abs_neg,abs_of_nonneg (by positivity)]
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (c.chord_bound hx hy)
    (show 0 ≤ 2/J by positivity)) (c.high x hx) (norm_nonneg _)
      (by have := c.pos; positivity))
    (m.angle.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ pg.le size 2) (by norm_num)))

theorem angle_right (c : ContactBounds S s B K i) (hx : x ∈ i) (hy : y ∈ i)
    (m : Margin K γ J) (size : γ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖) :
    2/J ≤ |inner ℝ (Frame.direction (S.grad s i x-S.grad s i y))
      (Frame.direction (S.res s i y))| := by
  have a := c.angle hy hx m (by rw [← neg_sub,map_neg,norm_neg]; exact size)
  rwa [← neg_sub _ (S.grad s i y),Frame.direction,norm_neg,smul_neg,inner_neg_left,
    abs_neg] at a

theorem transverse (c : ContactBounds S s B K i) (hx : x ∈ i) (unit : ‖P‖ = 1)
    (perp : inner ℝ P (Frame.direction (S.res s i x)) = 0) :
    1/(2*K^2) ≤ ‖s.P P‖ := by
  have pk := c.pos
  rcases c.upright with eq|up
  · rw [Scale.P,Scale.axis_apply,eq,sub_self,zero_mul,zero_smul,add_zero,unit,
      div_le_iff₀ (by positivity)]
    nlinarith only [c.big]
  · have orth : inner ℝ P (S.res s i x) = 0 := by
      conv_lhs => rhs; rw [Frame.dir_eq (c.res_pos hx)]
      rw [real_inner_smul_right,perp,mul_zero]
    have w := s.transverse orth
    rw [unit,one_mul] at w
    have d := (up x hx).trans (w.trans (mul_le_mul_of_nonneg_left (c.high x hx)
      (by positivity)))
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ pk).mp d]

end ContactBounds

theorem res_change (S : Sample E χ) (s : Scale E) (i : Finset S.label) (x y : S.label) :
    ‖S.res s i x-S.res s i y‖ ≤ ‖s.P (S.grad s i x-S.grad s i y)‖ := by
  rw [Sample.res,Sample.res,Sample.grad,Sample.grad,s.residual,s.residual,
    sub_sub_sub_cancel_left,← map_sub,← map_sub,← neg_sub,map_neg,map_neg,norm_neg]
  exact s.contract _

end Voronoi.Exponent.Local
