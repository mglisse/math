import Voronoi.Exponent.HeightError
import Voronoi.Exponent.Frame

/-!
# Consequences of the two opposite height bounds

The same estimates give the transverse Lipschitz bound, the plane
approximation for comparable labels and a direct one-sided test for
widely different labels.
-/

namespace Voronoi.Exponent.Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W L R U T : E} {r s x y t K ε : ℝ} {f : Frame E}

def Bounds (W L R : E) (y r s : ℝ) : Prop :=
  inner ℝ W R - s*‖W‖ ≤ y ∧ y ≤ inner ℝ W L + r*‖W‖

theorem Bounds.lipschitz (h : Bounds W L R y r s)
    (left : ‖L‖+r ≤ K) (right : ‖R‖+s ≤ K) : |y| ≤ K*‖W‖ := by
  rw [abs_le]
  constructor
  · linarith only [h.1,(abs_le.mp (abs_real_inner_le_norm W R)).1,
      mul_le_mul_of_nonneg_right right (norm_nonneg W)]
  · linarith only [h.2,(abs_le.mp (abs_real_inner_le_norm W L)).2,
      mul_le_mul_of_nonneg_right left (norm_nonneg W)]

theorem Bounds.near_plane (h : Bounds W L R y r s)
    (left : ‖L-U‖+r ≤ ε) (right : ‖R-U‖+s ≤ ε) :
    |y-inner ℝ W U| ≤ ε*‖W‖ := by
  have a := abs_real_inner_le_norm W (L-U)
  have b := abs_real_inner_le_norm W (R-U)
  rw [inner_sub_right] at a b
  rw [abs_le]
  constructor
  · linarith only [h.1,(abs_le.mp b).1,
      mul_le_mul_of_nonneg_right right (norm_nonneg W)]
  · linarith only [h.2,(abs_le.mp a).2,
      mul_le_mul_of_nonneg_right left (norm_nonneg W)]

theorem Bounds.force (h : Bounds W L R y r s) : -((r+s)*‖W‖) ≤ inner ℝ W (L-R) := by
  rw [inner_sub_right]
  linarith only [h.1,h.2]

theorem Bounds.axis (h : Bounds W L R y r s) (pt : 0 < t)
    (small : 8*(r+s) ≤ ‖L-R‖) (unit : ‖T‖ = 1) (close : ‖W-t • T‖ ≤ t/8) :
    -(‖L-R‖/2) ≤ inner ℝ T (L-R) := by
  have n := norm_le_norm_sub_add W (t • T)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,unit,mul_one] at n
  have e := (abs_real_inner_le_norm (W-t • T) (L-R)).trans
    (mul_le_mul_of_nonneg_right close (norm_nonneg _))
  rw [inner_sub_left,real_inner_smul_left] at e
  have b : ‖W‖ ≤ 2*t := by linarith only [close,n,pt]
  apply le_of_mul_le_mul_left _ pt
  linarith only [h.force,mul_le_mul_of_nonneg_right small (norm_nonneg W),
    mul_le_mul_of_nonneg_right b (norm_nonneg (L-R)),(abs_le.mp e).2,
    mul_nonneg pt.le (norm_nonneg (L-R))]

theorem large_transverse (f : Frame E) {W' : E} {y' t' : ℝ}
    (orth : inner ℝ (L-R) f.N = 0)
    (small : 8*(r+s) ≤ ‖L-R‖) (a : Bounds W L R y r s)
    (b : Bounds W' L R y' r s) (pt : 0 < t) (pt' : 0 < t')
    (pos : ‖W-t • f.T‖ ≤ t/8) (neg : ‖W'-t' • (-f.T)‖ ≤ t'/8) :
    ‖L-R‖/2 ≤ |inner ℝ f.e (L-R)| := by
  have u := a.axis pt small f.normT pos
  have v := b.axis pt' small (show ‖-f.T‖ = 1 by rw [norm_neg,f.normT]) neg
  rw [inner_neg_left] at v
  have c := f.norm_bound (L-R)
  rw [orth,abs_zero,real_inner_comm f.T (L-R),real_inner_comm f.e (L-R)] at c
  have g : |inner ℝ f.T (L-R)| ≤ ‖L-R‖/2 := abs_le.mpr ⟨u,by linarith only [v]⟩
  linarith only [c,g]

theorem Bounds.fixed_order (h : Bounds (x • f.e) L R y r s)
    (different : L ≠ R) (small : 8*(r+s) ≤ ‖L-R‖)
    (trans : ‖L-R‖/2 ≤ |inner ℝ f.e (L-R)|) (ne : x ≠ 0) :
    0 < x * inner ℝ f.e (L-R) := by
  have e := h.force
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,f.norme,mul_one] at e
  by_contra! contra
  have a := mul_le_mul_of_nonneg_left trans (abs_nonneg x)
  rw [← abs_mul,abs_of_nonpos contra] at a
  linarith only [a,e,mul_le_mul_of_nonneg_right small (abs_nonneg x),
    mul_pos (abs_pos.mpr ne) (norm_pos_iff.mpr (sub_ne_zero.mpr different))]

omit [InnerProductSpace ℝ E] in
/-- If the lower size and upper size constants are c and M,
a ratio at least 2M/c makes one of the slopes dominate. -/
theorem wide_ratio {b d c M : ℝ} (pb : 0 < b) (pd : 0 < d) (separated : 2*M*b ≤ c*d)
    (largest : c ≤ b*‖L‖) (smallest : d*‖R‖ ≤ M) :
    c/2 ≤ b*‖L-R‖ := by
  have z : b*‖R‖ ≤ c/2 := by
    apply le_of_mul_le_mul_left _ pd
    linarith only [mul_le_mul_of_nonneg_left smallest pb.le,separated]
  linarith only [z,largest,mul_le_mul_of_nonneg_left (norm_le_norm_sub_add L R) pb.le]

end Voronoi.Exponent.Height
