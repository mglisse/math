import Voronoi.Exponent.TallBlocks
import Voronoi.Exponent.SeriesCodes

/-!
# A later occurrence keeps the earlier horizontal residual large

A second occurrence of the tested label suffices. There is no
restriction on its residual there. The proof uses a distant supporter
of the earlier mark, without a requirement on its color.
-/

namespace Voronoi.Exponent.Tall

open Height Finset Nearest

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N X Y : E} {i j : Site E} {K : ℝ}

theorem vertical (unit : ‖N‖ = 1) (p : 0 < K) (hi : ‖i.foot X‖ ≤ K)
    (ht : 2*K ≤ z N X) (tie : i.score X = j.score X)
    (far : 1/2 ≤ ‖j.foot X-i.foot X‖) (small : ‖rad N X i‖ ≤ 1/8) :
    1/32 ≤ z N X * z N (j.foot X-i.foot X) := by
  let D := j.foot X-i.foot X
  have a : inner ℝ D (i.residual X) = ‖D‖^2/2 := by
    have e := i.tie_dot j X tie
    rw [← neg_sub,inner_neg_left,norm_neg] at e
    unfold D
    linarith only [e]
  have r : ‖h N (i.residual X)‖ ≤ 1/8 := by
    rw [Site.residual,map_sub]
    exact small
  have u := real_inner_le_norm (h N D) (h N (i.residual X))
  have b := u.trans (mul_le_mul (h_bound unit _) r (norm_nonneg _) (norm_nonneg _))
  have v : 1/2 ≤ ‖D‖ := far
  have f : 1/16 ≤ z N D * (z N X-z N (i.foot X)) := by
    rw [dot unit] at a
    have q : z N (i.residual X) = z N X-z N (i.foot X) := map_sub _ _ _
    rw [q] at a
    linarith only [a,b,v,sq_nonneg (‖D‖-1/2)]
  have l := abs_le.mp ((z_bound unit _).trans hi)
  have pd : 0 < z N D := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) f)
    (by linarith only [ht,p,l.2])
  change 1/32 ≤ z N X*z N D
  linarith only [f,mul_le_mul_of_nonneg_left (show z N X-z N (i.foot X) ≤ 2*z N X
    by linarith only [ht,p,l.1]) pd.le]

theorem late (unit : ‖N‖ = 1) (hx : ‖i.foot X‖ ≤ K) (hj : ‖j.foot X‖ ≤ K)
    (hy : ‖i.foot Y‖ ≤ K) (hor : ‖h N Y‖ ≤ K) (wins : j.score Y ≤ i.score Y) :
    z N Y * z N (j.foot X-i.foot X) ≤ 5*K^2 := by
  have p := (norm_nonneg _).trans hx
  have s := (abs_sub _ _).trans (add_le_add ((i.sizes X).2.trans hx) ((i.sizes Y).2.trans hy))
  have q := pow_le_pow_left₀ (abs_nonneg _) s 2
  rw [sq_abs] at q
  have a := i.power_at Y (i.station X)
  have b := j.power_at Y (j.station X)
  rw [← Site.foot] at a b
  have err : inner ℝ Y (j.foot X-i.foot X) ≤ 3*K^2 := by
    rw [inner_sub_right]
    linarith only [wins,a,b,q,sq_nonneg (j.station X-j.station Y),
      sq_nonneg ‖i.foot X‖,pow_le_pow_left₀ (norm_nonneg _) hj 2,sq_nonneg K]
  have c := (abs_real_inner_le_norm (h N Y) (h N (j.foot X-i.foot X))).trans
    (mul_le_mul hor ((h_bound unit _).trans ((norm_sub_le _ _).trans (add_le_add hj hx)))
      (norm_nonneg _) p)
  rw [dot unit] at err
  linarith only [err,(abs_le.mp c).1]

theorem residual_bound (unit : ‖N‖ = 1) (p : 0 < K) (hi : ‖i.foot X‖ ≤ K)
    (ht : 2*K ≤ z N X) (tie : i.score X = j.score X)
    (far : 1/2 ≤ ‖j.foot X-i.foot X‖) (hj : ‖j.foot X‖ ≤ K)
    (hy : ‖i.foot Y‖ ≤ K) (hor : ‖h N Y‖ ≤ K) (wins : j.score Y ≤ i.score Y)
    (big : 200*K^2*z N X ≤ z N Y) : 1/8 ≤ ‖rad N X i‖ := by
  by_contra! h
  have a := vertical unit p hi ht tie far h.le
  have b := late unit hi hj hy hor wins
  have d := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) a)
    (by linarith only [p,ht])
  linarith only [b,mul_le_mul_of_nonneg_left a (sq_nonneg K),
    mul_le_mul_of_nonneg_right big d.le,sq_pos_of_pos p]

end Voronoi.Exponent.Tall
