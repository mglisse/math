import Voronoi.Arbitrary.Sphere

/-!
# Signed projection comparisons
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

noncomputable def sign (a : Bool) : ℝ := if a then 1 else -1

noncomputable def side (t : ℝ) : Bool := decide (0 ≤ t)

@[simp] theorem abs_sign (a : Bool) : |sign a| = 1 := by cases a <;> simp [sign]

@[simp] theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by cases a <;> simp [sign]

theorem signed_le (a : Bool) (t : ℝ) : sign a*t ≤ |t| := by
  cases a
  · simpa [sign] using neg_le_abs t
  · simpa [sign] using le_abs_self t

theorem signed_eq (a : Bool) (h : 0 ≤ sign a*t) : sign a*t = |t| := by
  rw [← abs_of_nonneg h,abs_mul,abs_sign,one_mul]

@[simp] theorem signed_side (t : ℝ) : sign (side t)*t = |t| := by
  by_cases q : 0 ≤ t
  · simp [side,sign,q,abs_of_nonneg q]
  · simp [side,sign,q,abs_of_neg (lt_of_not_ge q)]

theorem signed_unique {a b : Bool} (h : 0 < sign a*t) (g : 0 < sign b*t) : a = b := by
  cases a <;> cases b <;> simp [sign] at * <;> linarith

theorem abs_combo {a b : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) :
    |s*a+t*b| ≤ s*|a|+t*|b| := by
  simpa only [abs_mul,abs_of_nonneg p,abs_of_nonneg q] using abs_add_le (s*a) (t*b)

theorem signed_combo {a b : ℝ} (p : 0 ≤ s) (q : 0 ≤ t)
    (e : side a = side b) : |s*a+t*b| = s*|a|+t*|b| := by
  refine le_antisymm (abs_combo p q) ?_
  have h := signed_side a
  rw [e] at h
  have g : sign (side b) * (s*a+t*b) = s*|a|+t*|b| := by
    rw [mul_add,mul_left_comm,mul_left_comm _ t,h,signed_side]
  exact g.symm.trans_le (signed_le _ _)

theorem projection_combo {a b c d : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (u : s+t = 1)
    (e : side a = side b) (l : |c| < |a|) (r : |d| < |b|) :
    |s*c+t*d| < |s*a+t*b| := by
  rw [signed_combo p q e]
  refine (abs_combo p q).trans_lt ?_
  rcases p.eq_or_lt with f|f
  · rw [← f,zero_add] at u
    rw [← f,u]
    simpa
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l f) (mul_le_mul_of_nonneg_left r.le q)

theorem same_foot_score (e : (L i).foot x = (L j).foot x) (v : R3) :
    (L i).score (x+v) - (L j).score (x+v) =
      ((inner ℝ (L i).u v)^2 - (inner ℝ (L j).u v)^2) / 2 := by
  have q : (L i).score x = (L j).score x := by rw [← (L i).power,← (L j).power,e]
  have g (a : Site R3) : a.score (x+v) = a.score x + inner ℝ (a.foot x) v +
      (inner ℝ a.u v)^2/2 := by simpa only [one_smul,one_mul] using expand_score a x v 1
  rw [g,g,e,q]
  ring

theorem foot_compare (e : (L i).foot x = (L j).foot x) :
    (L j).score y < (L i).score y ↔ |inner ℝ (L j).u (y-x)| < |inner ℝ (L i).u (y-x)| := by
  have q := same_foot_score e (y-x)
  rw [add_sub_cancel] at q
  rw [← sub_pos,q,div_pos_iff_of_pos_right (by norm_num),sub_pos]
  exact sq_lt_sq

theorem foot_tie (e : (L i).foot x = (L j).foot x) :
    (L i).score y = (L j).score y ↔ |inner ℝ (L i).u (y-x)| = |inner ℝ (L j).u (y-x)| := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,foot_compare e,
    foot_compare e.symm,not_lt,not_lt]

end Voronoi.Arbitrary
