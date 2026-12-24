import Voronoi.Lever.Station

/-!
# The long chord controls the perpendicular reading
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

/-- The diameter is at most four times the length of the
component of the chord along the second line. -/
structure Long (A : Sphere u) (v : Site R3) (ε d : ℝ) : Prop where
  sign : |ε| = 1
  pos : 0 < d
  tie : A.Tied v
  chord : A.len v ≤ d
  reach : d ≤ 4*(A.r*(ε*read A.n v))

theorem Long.positive (g : Long A v ε d) : 0 < ε*read A.n v :=
  pos_of_mul_pos_right (by linarith only [g.pos,g.reach] : 0 < A.r*(ε*read A.n v)) A.pos.le

theorem Long.abs (g : Long A v ε d) : ε*read A.n v = |read A.n v| :=
  eq_abs g.sign g.positive.le

theorem Long.bound (g : Long A v ε d) :
    |inner ℝ A.n (perp v A.q)| ≤ 2*d*(ε*read A.n v) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*A.r by linarith only [A.pos])
  have t := pow_le_pow_left₀ (show 0 ≤ A.len v from norm_nonneg _) g.chord 2
  linarith only [t,A.support g.tie,mul_le_mul_of_nonneg_left g.reach g.pos.le]

theorem Long.dist (g : Long A v ε d) : ‖perp v A.q‖ ≤ d :=
  (A.perp_le _).trans g.chord

theorem Long.origin (g : Long A v ε d) (z : u.foot Z = Z)
    (a : ‖u.u-v.u‖ ≤ 1) (l : d ≤ W) (x : |A.shift Z| ≤ 10*W) :
    |inner ℝ A.n (perp v Z)| ≤ 20*W*(ε*read A.n v) := by
  have b := g.bound
  rw [A.shift_read v z] at b
  have s := align u v a
  have t : |A.shift Z * read u.u v * read A.n v| ≤ 10*W*(ε*read A.n v) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [s.1] : 0 ≤ read u.u v),g.abs]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) s.2).trans x) (abs_nonneg _)
  have w : 0 ≤ W := g.pos.le.trans l
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp t).1,
    (abs_le.mp t).2,mul_nonneg w g.positive.le,
    mul_le_mul_of_nonneg_right l g.positive.le]

end
end Voronoi.Lever
