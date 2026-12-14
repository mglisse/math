import Voronoi.Arbitrary.Pure

/-!
# A normalized chord and the error in a squared projection
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

open Frame

variable {u w : R3}

theorem projection_abs (e : ‖u‖ = 1) (p : ‖w‖ ≤ 1) : |inner ℝ u w| ≤ 1 :=
  (abs_real_inner_le_norm u w).trans (by rwa [e,one_mul])

theorem dir_short (v : R3) : ‖direction v‖ ≤ 1 := by
  by_cases q : v = 0
  · simp [q,direction]
  · exact (dir_unit (norm_pos_iff.mpr q)).le

theorem dir_scale (v : R3) : ‖v‖ • direction v = v := by
  by_cases q : v = 0
  · simp [q]
  · exact (dir_eq (norm_pos_iff.mpr q)).symm

theorem dir_dot (u v : R3) : ‖v‖ * inner ℝ u (direction v) = inner ℝ u v := by
  rw [← real_inner_smul_right,dir_scale]

theorem chord_error {a b c d : ℝ} (p : 0 ≤ s)
    (u : |a| ≤ 1) (v : |b| ≤ 1) (l : |c*a-d*b| ≤ s) (r : |c-d| ≤ s) :
    |c*a^2-d*b^2| ≤ 3*s := by
  have g : |a+b| ≤ 2 := (abs_add_le a b).trans (by linarith)
  have f : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul u v (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : |(c*a-d*b)*(a+b)| ≤ s*2 := by
    rw [abs_mul]
    exact mul_le_mul l g (abs_nonneg _) p
  have h : |(d-c)*(a*b)| ≤ s*1 := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul r f (abs_nonneg _) p
  rw [show c*a^2-d*b^2 = (c*a-d*b)*(a+b)+(d-c)*(a*b) by ring]
  exact (abs_add_le _ _).trans ((add_le_add e h).trans_eq (by ring))

noncomputable def chord (w z : R3) (s : ℝ) := (1-s) • w + s • z

theorem chord_dot (u w z : R3) (s : ℝ) :
    inner ℝ u (chord w z s) = (1-s)*inner ℝ u w + s*inner ℝ u z := by
  simp only [chord,inner_add_right,real_inner_smul_right]

theorem chord_norm (a : ‖w‖ = 1) (b : ‖z‖ = 1) (p : 0 ≤ s) (q : s ≤ 1) :
    |‖chord w z s‖-(1-s)| ≤ s := by
  have e := abs_norm_sub_norm_le (chord w z s) ((1-s) • w)
  rw [chord,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    a,b,mul_one,mul_one,abs_of_nonneg p,abs_of_nonneg (sub_nonneg.mpr q)] at e
  exact e

theorem projected_chord (e : ‖u‖ = 1) (a : ‖w‖ = 1) (b : ‖z‖ = 1)
    (p : 0 ≤ s) (q : s ≤ 1) :
    |‖chord w z s‖ * (inner ℝ u (direction (chord w z s)))^2 -
      (1-s)*(inner ℝ u w)^2| ≤ 3*s := by
  refine chord_error p (projection_abs e (dir_short _)) (projection_abs e a.le)
    ?_ (chord_norm a b p q)
  rw [dir_dot,chord_dot,add_sub_cancel_left,abs_mul,abs_of_nonneg p]
  exact (mul_le_mul_of_nonneg_left (projection_abs e b.le) p).trans_eq (mul_one _)

noncomputable def slope (L : α → Site R3) (x : R3) (i j : α) (t : ℝ) (w : R3) :=
  inner ℝ ((L i).foot x - (L j).foot x) w +
    t*((inner ℝ (L i).u w)^2-(inner ℝ (L j).u w)^2)/2

theorem slope_eq (h : (L i).score x = (L j).score x) (t : ℝ) (w : R3) :
    (L i).score (x+t • w) - (L j).score (x+t • w) = t*slope L x i j t w := by
  rw [expand_score,expand_score,h,slope,inner_sub_left]
  ring

theorem chord_wins (a : ‖w‖ = 1) (b : ‖z‖ = 1) (p : 0 < s) (q : s ≤ 1) (r : 0 ≤ t)
    (start : 0 ≤ slope L x i j t w)
    (finish : 3*t < inner ℝ ((L i).foot x - (L j).foot x) z) :
    0 < ‖chord w z s‖ * slope L x i j t (direction (chord w z s)) := by
  have g := mul_nonneg (sub_nonneg.mpr q) start
  have h := mul_lt_mul_of_pos_left finish p
  have l := mul_le_mul_of_nonneg_left (abs_le.mp
    (projected_chord (L i).unit a b p.le q)).1 r
  have m := mul_le_mul_of_nonneg_left (abs_le.mp
    (projected_chord (L j).unit a b p.le q)).2 r
  unfold slope at g ⊢
  rw [mul_add,dir_dot,chord_dot]
  linarith only [g,h,l,m]

end Voronoi.Arbitrary
