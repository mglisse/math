import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Comparing two empty spheres

Both maximizers in the comparison are fixed points on physical sites.
They need not belong to the same graph, or even share a label. The
positive multipliers allow either division by height (§9) or by norm
(§6.2) in EXPONENT.md.
-/

namespace Voronoi.Exponent.Pressure

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Add the two directed comparisons with arbitrary nonnegative weights. -/
theorem weighted (X Y Q S : E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (x : ‖X-Q‖^2 ≤ ‖X-S‖^2) (y : ‖Y-S‖^2 ≤ ‖Y-Q‖^2) :
    (u-v)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ (u • X - v • Y) (Q-S) := by
  rw [norm_sub_sq_real, norm_sub_sq_real] at x y
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_right,inner_sub_right]
  linarith only [mul_le_mul_of_nonneg_left x hu, mul_le_mul_of_nonneg_left y hv]

/-- In a frame at unit vertical height the two vertical coordinates
cancel. The vector on the right can have identically zero vertical part. -/
theorem height (X Y Q S N V W : E) {z Z : ℝ} (hz : 0 < z) (hZ : 0 < Z)
    (ex : z⁻¹ • X = N+V) (ey : Z⁻¹ • Y = N+W)
    (x : ‖X-Q‖^2 ≤ ‖X-S‖^2) (y : ‖Y-S‖^2 ≤ ‖Y-Q‖^2) :
    (z⁻¹-Z⁻¹)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ (V-W) (Q-S) := by
  have cmp := weighted X Y Q S (inv_nonneg.mpr hz.le) (inv_nonneg.mpr hZ.le) x y
  rwa [ex,ey,add_sub_add_left_eq_sub] at cmp

/-- Cancel the sum of norms after Cauchy–Schwarz. This retains a linear
gain from the difference of the two foot norms. -/
theorem norm_gain (V Q S : E) {u v : ℝ} (hq : 0 < ‖Q‖)
    (h : (u-v)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ V (Q-S)) :
    (u-v)*(‖Q‖-‖S‖)/2 ≤ ‖V‖ := by
  apply (mul_le_mul_iff_left₀ (show 0 < ‖Q‖+‖S‖ from add_pos_of_pos_of_nonneg hq (norm_nonneg _))).mp
  calc
    _ = (u-v)*(‖Q‖^2-‖S‖^2)/2 := by ring
    _ ≤ inner ℝ V (Q-S) := h
    _ ≤ ‖V‖ * ‖Q-S‖ := real_inner_le_norm _ _
    _ ≤ ‖V‖ * (‖Q‖+‖S‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

/-- A large early foot and a small later foot force a change of viewing
angle when the second height is at least twice the first. -/
theorem angle_gap (V W Q S : E) {z Z d : ℝ}
    (hz : 0 < z) (hzZ : 2*z ≤ Z) (hd : 0 < d)
    (large : d/2 ≤ ‖Q‖) (small : ‖S‖ ≤ d/100)
    (h : (z⁻¹-Z⁻¹)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ (V-W) (Q-S)) :
    d / z / 10 ≤ ‖V-W‖ := by
  have hZ : 0 < Z := by linarith
  have hdiff : z⁻¹/2 ≤ z⁻¹-Z⁻¹ := by
    have := one_div_le_one_div_of_le (by positivity : 0 < 2*z) hzZ
    rw [one_div,one_div,mul_inv] at this
    linarith
  have gain := norm_gain _ _ _ (by linarith : 0 < ‖Q‖) h
  have prod := mul_le_mul hdiff (by linarith : 2*d/5 ≤ ‖Q‖-‖S‖)
    (by positivity) (by linarith [inv_pos.mpr hz])
  rw [div_eq_mul_inv d z]
  linarith only [prod,gain]

/-- Consecutive failures in the height order have separated angles.
This holds against every mark in the preceding block. -/
theorem angle_growth (V W Q S : E) {z Z d : ℝ}
    (hz : 0 < z) (hzZ : 2*z ≤ Z) (hd : 0 < d)
    (large : d/2 ≤ ‖Q‖) (small : ‖S‖ ≤ d/100)
    (horizontal : ‖V‖ ≤ d / z / 100)
    (h : (z⁻¹-Z⁻¹)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ (V-W) (Q-S)) :
    9 * ‖V‖ ≤ ‖W‖ ∧ 9/100 * (d/z) ≤ ‖W‖ := by
  have := (angle_gap V W Q S hz hzZ hd large small h).trans (norm_sub_le V W)
  constructor <;> linarith

/-- The implication (40) for arbitrary large M, with explicit margins
on the horizontal positions and the near-foot fraction. -/
theorem diameter_growth (V W Q S : E) {z Z d D M : ℝ}
    (hz : 0 < z) (hM : 2 ≤ M) (hzZ : M*z ≤ Z) (hd : 0 < d)
    (large : d/2 ≤ ‖Q‖) (small : 100*M*‖S‖ ≤ D)
    (hV : 100*z*‖V‖ ≤ d) (hW : 100*Z*‖W‖ ≤ D)
    (h : (z⁻¹-Z⁻¹)*(‖Q‖^2-‖S‖^2)/2 ≤ inner ℝ (V-W) (Q-S)) :
    M*d < D := by
  by_contra! hD
  have mp : 0 < M := by linarith
  have hS : ‖S‖ ≤ d/100 := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [hD,small]
  have zZ : 2*z ≤ Z := (mul_le_mul_of_nonneg_right hM hz.le).trans hzZ
  have smallV : ‖V‖ ≤ d/z/100 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<100), le_div_iff₀ hz]
    linarith
  have w := (angle_growth _ _ _ _ hz zZ hd large hS smallV h).2
  rw [← mul_div_assoc,div_le_iff₀ hz] at w
  have a := mul_le_mul_of_nonneg_left w mp.le
  have b := mul_le_mul_of_nonneg_right hzZ (norm_nonneg W)
  linarith only [hD,hW,a,b,mul_pos mp hd]

/-- The same pressure bound with the viewing direction as parameter,
as in (25). -/
theorem separated_direction (X Y Q S : E) {t T d C : ℝ}
    (ht : 0 < t) (htT : 2*t ≤ T) (hd : 0 < d) (hc : 0 < C) (htd : t ≤ C*d)
    (large : d/2 ≤ ‖Q‖) (close : ‖t⁻¹ • X - T⁻¹ • Y‖ < 1/(16*C))
    (x : ‖X-Q‖^2 ≤ ‖X-S‖^2) (y : ‖Y-S‖^2 ≤ ‖Y-Q‖^2) :
    d/4 < ‖S‖ := by
  by_contra! hs
  have hT : 0 < T := by linarith
  have cmp := weighted X Y Q S (inv_nonneg.mpr ht.le) (inv_nonneg.mpr hT.le) x y
  have gap := (norm_gain _ _ _ (by linarith : 0 < ‖Q‖) cmp).trans_lt close
  have hdif : t⁻¹/2 ≤ t⁻¹-T⁻¹ := by
    have := one_div_le_one_div_of_le (by positivity : 0 < 2*t) htT
    rw [one_div,one_div,mul_inv] at this
    linarith
  have prod := mul_le_mul hdif (by linarith : d/4 ≤ ‖Q‖-‖S‖)
    (by positivity) (by linarith [inv_pos.mpr ht])
  have step : d/(16*t) < 1/(16*C) := by
    rw [div_eq_mul_inv d, mul_inv]
    linarith only [prod,gap]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at step
  linarith

/-- Rewriting the height comparison as (43). Both angular magnitudes
are positive in this part of the proof. -/
theorem brackets (T U Q S : E) {x y u v l L A : ℝ}
    (hu : x*l=u*A) (hv : y*L=v*A)
    (h : (u-v)*A ≤ inner ℝ (x • T - y • U) (Q-S)) :
    y * (inner ℝ U (Q-S)-L) ≤ x * (inner ℝ T (Q-S)-l) := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left] at h
  linarith

/-- Error when replacing the later direction by the earlier one
and dropping the small foot. -/
theorem bracket_error (T U Q S : E) (unit : ‖U‖ = 1) :
    |inner ℝ U (Q-S)-inner ℝ T Q| ≤ ‖U-T‖*‖Q‖ + ‖S‖ := by
  have eq : inner ℝ U (Q-S)-inner ℝ T Q = inner ℝ (U-T) Q - inner ℝ U S := by
    rw [inner_sub_right,inner_sub_left]
    ring
  rw [eq]
  exact (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (by simpa [unit] using abs_real_inner_le_norm U S))

end Physical

section Angles

/-- A positive later factor gives separation in the decreasing direction. -/
theorem decreasing {a b x y k M d : ℝ} (hd : 0 < d) (hm : 0 < M) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y)
    (cmp : y*b ≤ x*a) (sign : 0 < b) (sep : k*d ≤ b-a)
    (bound : a ≤ M*d) : (1+k/M)*y ≤ x := by
  have ha : 0 < a := pos_of_mul_pos_right ((mul_pos hy sign).trans_le cmp) hx.le
  have hxy : k*d*y ≤ (x-y)*a := by
    linarith only [cmp,mul_le_mul_of_nonneg_right sep hy.le]
  have hyx : y ≤ x := by
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      ((mul_nonneg (mul_nonneg hk.le hd.le) hy.le).trans hxy) ha)
  have step := hxy.trans (mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr hyx))
  have step' : k*y ≤ (x-y)*M := by
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [step]
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact (le_sub_iff_add_le'.mp ((div_le_iff₀ hm).mpr
    (by linarith only [step'] : k*y ≤ (x-y)*M)))

/-- If both brackets are negative, the same argument applies with
the roles and signs reversed. -/
theorem increasing {a b x y k M d : ℝ} (hd : 0 < d) (hm : 0 < M) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y)
    (cmp : y*b ≤ x*a) (sign : a < 0) (sep : k*d ≤ b-a)
    (bound : -b ≤ M*d) : (1+k/M)*x ≤ y := by
  exact decreasing (a := -b) (b := -a) hd hm hk hy hx
    (by linarith) (neg_pos.mpr sign) (by linarith) bound

/-- One routine partition by the first mark alone fixes the direction
of growth of the viewing angle. The lower bound on the earlier penalty
and the upper bound on the later penalty can be arranged by separation
of the diameter bands. -/
theorem angle_order {x y p errX errY r s k M d : ℝ}
    (hd : 0 < d) (hm : 0 < M) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y)
    (ex : |errX| ≤ k*d/4) (ey : |errY| ≤ k*d/4)
    (early : 10*k*d ≤ r) (late : s ≤ k*d/4)
    (bx : |p+errX-r| ≤ M*d) (by' : |p+errY-s| ≤ M*d)
    (cmp : y*(p+errY-s) ≤ x*(p+errX-r)) :
    (p ≤ k*d → (1+k/M)*x ≤ y) ∧ (k*d < p → (1+k/M)*y ≤ x) := by
  have pos := mul_pos hk hd
  have ex₁ := (abs_le.mp ex).2
  have ey₁ := (abs_le.mp ey).1
  have sep : k*d ≤ (p+errY-s)-(p+errX-r) := by linarith
  constructor
  · intro hp
    exact increasing hd hm hk hx hy cmp (by linarith) sep (neg_le_abs _ |>.trans by')
  · intro hp
    exact decreasing hd hm hk hx hy cmp (by linarith) sep ((le_abs_self _).trans bx)

/-- Only the later penalty needs an upper bound. In particular
the growth rate can be independent of the lower cutoff on |w|. -/
theorem angle_order_linear {x y p errX errY r s k C d : ℝ}
    (hd : 0 < d) (hc : 0 < C) (hk : 0 < k) (sk : k ≤ 1)
    (hx : 0 < x) (hy : 0 < y)
    (ex : |errX| ≤ k*d/4) (ey : |errY| ≤ k*d/4)
    (early : 10*k*d ≤ r) (late : s ≤ k*d/4) (base : |p| ≤ C*d)
    (cmp : y*(p+errY-s) ≤ x*(p+errX-r)) :
    (p ≤ k*d → (1+k/(C+1))*x ≤ y) ∧ (k*d < p → (1+k/(C+1))*y ≤ x) := by
  have pos := mul_pos hk hd
  have small := mul_le_mul_of_nonneg_right sk hd.le
  have ex₁ := (abs_le.mp ex).2
  have ey₁ := (abs_le.mp ey).1
  obtain ⟨a,b⟩ := abs_le.mp base
  have sep : k*d ≤ (p+errY-s)-(p+errX-r) := by linarith
  constructor
  · intro hp
    exact increasing hd (by positivity) hk hx hy cmp (by linarith) sep (by linarith)
  · intro hp
    exact decreasing hd (by positivity) hk hx hy cmp (by linarith) sep (by linarith)

end Angles

section OtherFoot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a winning pair, eliminate the difference of the two squared
stations using equality of the scores. -/
theorem foot_difference {a b sa sb h k z : ℝ} (w p q : E)
    (fa : a^2 = ‖p‖^2 + sa^2) (fb : b^2 = ‖q‖^2 + sb^2)
    (tie : inner ℝ w p + z*h - ‖p‖^2/2 + sa^2/2 =
      inner ℝ w q + z*k - ‖q‖^2/2 + sb^2/2) :
    b^2 = a^2 + 2 * inner ℝ w (p-q) + 2*z*(h-k) + 2*(‖q‖^2-‖p‖^2) := by
  rw [inner_sub_right]
  linarith

/-- At the later pair occurrence, a bound on either foot, offset
norms and the vertical difference from an earlier occurrence suffice. -/
theorem later_foot_bound {a b z h k C d R : ℝ} (w p q : E)
    (ha : |a| ≤ d)
    (hp : ‖p‖ ≤ C*d) (hq : ‖q‖ ≤ C*d)
    (gap : z*(h-k) ≤ C*d^2*R)
    (eq : b^2 = a^2 + 2 * inner ℝ w (p-q) + 2*z*(h-k) + 2*(‖q‖^2-‖p‖^2)) :
    b^2 ≤ (1+2*C^2)*d^2 + 4*C*d*‖w‖ + 2*C*d^2*R := by
  have dot := (real_inner_le_norm w (p-q)).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le p q).trans (add_le_add hp hq)) (norm_nonneg w))
  have asq : a^2 ≤ d^2 := sq_le_sq.mpr (ha.trans (le_abs_self d))
  have qsq := pow_le_pow_left₀ (norm_nonneg q) hq 2
  linarith only [eq,dot,asq,qsq,gap,sq_nonneg ‖p‖]

/-- The factor O(R^(-1/2)) in §9.1 for the other foot, expressed
without taking square roots. Here R is the ratio of the two heights. -/
theorem second_foot_small {b W C d R : ℝ}
    (hd : 0 < d) (hc : 1 ≤ C) (hr : 1 ≤ R) (view : R*d ≤ 20*W)
    (bound : b^2 ≤ (1+2*C^2)*d^2 + 4*C*d*W + 2*C*d^2*R) :
    R*b^2 ≤ 2080*C^2*W^2 := by
  have rp : 0 < R := by linarith
  have wp : 0 < W := by linarith [mul_pos rp hd]
  have cp : 0 < C := by linarith
  have a : R^2*d^2 ≤ 400*W^2 := by
    linarith only [pow_le_pow_left₀ (mul_pos rp hd).le view 2]
  have a' : R*d^2 ≤ 400*W^2 := by
    have rr : R ≤ R^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right rr (sq_nonneg d)).trans a
  have b' : R*d*W ≤ 20*W^2 := by
    linarith only [mul_le_mul_of_nonneg_right view wp.le]
  have cc : C ≤ C^2 := by nlinarith
  have c1 : 1 ≤ C^2 := hc.trans cc
  linarith only [mul_le_mul_of_nonneg_left bound rp.le,a',
    mul_le_mul_of_nonneg_left a' (sq_nonneg C),mul_le_mul_of_nonneg_left a cp.le,
    mul_le_mul_of_nonneg_left b' cp.le,
    mul_le_mul_of_nonneg_right cc (sq_nonneg W),
    mul_le_mul_of_nonneg_right c1 (sq_nonneg W)]

end OtherFoot

end Voronoi.Exponent.Pressure
