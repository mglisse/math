import Voronoi.ContactOrder.Basic

/-!
# Comparison and injectivity in contact coordinates
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}

theorem compare_sq (a : i ∈ S.M) (c : j ∈ S.M) (p : x ∈ i) (w : x ∈ j)
    (bnd : band S) :
    dist (point S x i) (point S x j)^2 ≤ ‖S.X i-S.X j‖^2 - (S.r i-S.r j)^2 ∧
    ‖S.X i-S.X j‖^2 - (S.r i-S.r j)^2 ≤ 5 * dist (point S x i) (point S x j)^2 := by
  rw [← invariant a c p w,distance]
  have low := one_le_mul_of_one_le_of_one_le (bnd _ a).1 (bnd _ c).1
  have high : S.r i*S.r j ≤ 4 :=
    (mul_le_mul (bnd _ a).2 (bnd _ c).2 (S.positive_r _ c).le (by norm_num)).trans_eq (by norm_num)
  have us := norm_nonneg (S.Q i x-S.Q j x)
  have vs := norm_nonneg (normal S i x-normal S j x)
  generalize ‖S.Q i x-S.Q j x‖ = u at us ⊢
  generalize ‖normal S i x-normal S j x‖ = v at vs ⊢
  constructor
  · have s := mul_le_mul_of_nonneg_right low (sq_nonneg v)
    rcases le_total u v with h|h
    · rw [max_eq_right h]; nlinarith only [s, sq_nonneg u]
    · rw [max_eq_left h]; nlinarith only [s, sq_nonneg v]
  · linarith only [mul_le_mul_of_nonneg_right high (sq_nonneg v),
      pow_le_pow_left₀ us (le_max_left u v) 2,pow_le_pow_left₀ vs (le_max_right u v) 2]

theorem compare (a : S.Hit i x y) (c : S.Hit j x y) (p : band S) :
    dist (point S x i) (point S x j) ≤ 3 * dist (point S y i) (point S y j) := by
  have h := (compare_sq a.mem c.mem a.left c.left p).1.trans
    (compare_sq a.mem c.mem a.right c.right p).2
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h, sq_nonneg (dist (point S y i) (point S y j))]

theorem different (a : S.Hit i x y) : S.Q i x ≠ S.Q i y := by
  cases χ with
  | none => exact S.skew.feet a.ne _
  | some d =>
    have t : Recorded d S.L S.M S.X S.color := S.s.checks
    exact t.separate _ a.mem _ a.left _ a.right a.ne

theorem single_center (a : S.Hit i x y) (c : S.Hit j x y) (w : S.X i = S.X j) : i = j := by
  cases χ with
  | none => exact S.center_inj a.mem c.mem w
  | some d =>
    have t : Recorded d S.L S.M S.X S.color := S.s.checks
    exact t.once _ a.mem _ c.mem w _ a.left _ a.right a.ne c.left c.right

/-- Coincident data on one common label force coincident data at
the other end. The chord has positive length, so the two radii
are equal. Only uniqueness on this pair is needed. -/
theorem point_inj (a : S.Hit i x y) (c : S.Hit j x y) (b : band S)
    (e : point S x i = point S x j) : i = j := by
  have g : point S y i = point S y j := by
    have d := compare a.symm c.symm b
    rw [e,dist_self,mul_zero] at d
    exact dist_eq_zero.mp (le_antisymm d dist_nonneg)
  have f (z) (h : point S z i = point S z j) :
      S.X i-S.X j = (S.r i-S.r j) • normal S i z := by
    have q : S.Q i z = S.Q j z := congrArg Prod.fst h
    have t : normal S i z = normal S j z := congrArg Prod.snd h
    rw [center a.mem z,center c.mem z,q,t,add_sub_add_left_eq_sub,sub_smul]
  have r : S.r i = S.r j := by
    have p : (S.r i-S.r j) • (normal S i x-normal S i y) = 0 := by
      rw [smul_sub,← f x e,← f y g,sub_self]
    rcases smul_eq_zero.mp p with u|u
    · exact sub_eq_zero.mp u
    have h := sub_eq_zero.mp u
    have k := (center a.mem x).symm.trans (center a.mem y)
    rw [h] at k
    exact (different a (add_right_cancel k)).elim
  have k := f x e
  rw [r,sub_self,zero_smul] at k
  exact single_center a c (sub_eq_zero.mp k)

end
end Voronoi.ContactOrder
