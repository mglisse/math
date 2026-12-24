import Voronoi.Watch.Whole

/-!
# An obstacle taken from another sphere
-/

namespace Voronoi.Watch

open Exponent Exponent.Count Nearest ContactOrder
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T U P : R3}
variable {r s b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}

namespace Sphere
variable (A : Sphere u)

theorem read_lower (s : 2*‖perp v A.q‖ ≤ A.len v) :
    A.len v ≤ 2*(A.r*|read A.n v|) := by
  have p := A.pos
  have e := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)) s 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← abs_of_pos A.pos,← abs_mul,mul_pow,sq_abs]
  linarith only [A.len_sq v,e,sq_nonneg (A.r*read A.n v)]

/-- Use the partner at X as a losing line at A. -/
theorem obstacle (X : Sphere u) (tie : X.Tied v) (h : A.Safe v) :
    (A.r*read A.n v)^2 ≤
      (‖perp v X.q‖ + |A.shift X.q| * ‖u.u-v.u‖)^2 +
      2*A.r*((X.len v)^2/X.r + ‖A.n-X.n‖*‖perp v X.q‖)
      + 2*|A.shift X.q| * (A.r*|read A.n v|) := by
  have b : |inner ℝ X.n (perp v X.q)| ≤ (X.len v)^2/X.r := by
    rw [le_div_iff₀ X.pos]
    linarith only [X.support tie,sq_nonneg (X.len v)]
  have l := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
    ((reading_le A.n X.n (perp v X.q)).trans (add_le_add_left b _))) A.pos.le
  have e : |read u.u v| ≤ 1 := by
    simpa only [u.unit,v.unit,one_mul] using abs_real_inner_le_norm u.u v.u
  have k := neg_le_abs (A.shift X.q*read u.u v*(A.r*read A.n v))
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos A.pos] at k
  have z := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (abs_nonneg (A.shift X.q)))
    (mul_nonneg A.pos.le (abs_nonneg (read A.n v)))
  linarith only [A.whole h X.onLine,l,k,z]

theorem reverse_offset (Y : Sphere v) (e : A.center = Y.center) :
    ‖perp v A.q + perp u Y.q‖ ≤ 2 * A.len v * ‖u.u-v.u‖ := by
  let D := Y.q-A.q
  have xv : v.foot A.center = Y.q := e ▸ Y.own
  have g : A.len v = ‖D‖ := by rw [len,xv]
  have eq : perp v A.q + perp u Y.q =
      inner ℝ D (u.u-v.u) • u.u + inner ℝ D v.u • (u.u-v.u) := by
    have a : perp v A.q = -(inner ℝ D v.u) • v.u + D := by
      have d := foot_add v Y.q D (-1)
      rw [neg_one_smul,← sub_eq_add_neg,show Y.q - D = A.q by unfold D; abel,
        Y.onLine,neg_one_mul] at d
      rw [perp,d]
      unfold read D
      abel
    have b : perp u Y.q = inner ℝ D u.u • u.u - D := by
      have d := foot_add u A.q D 1
      rw [one_smul,show A.q + D = Y.q by unfold D; abel,A.onLine,one_mul] at d
      rw [perp,d]
      unfold read D
      abel
    rw [a,b,inner_sub_right]
    module
  rw [eq,g]
  have l := abs_real_inner_le_norm D v.u
  rw [v.unit,mul_one] at l
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,u.unit,mul_one]
  linarith only [abs_real_inner_le_norm D (u.u-v.u),
    mul_le_mul_of_nonneg_right l (norm_nonneg (u.u-v.u))]

end Sphere

end
end Voronoi.Watch
