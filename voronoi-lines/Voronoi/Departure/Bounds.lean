import Voronoi.Departure.Station

/-!
# Linear control of the error at the two stations
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

structure Pair (f : Frame E) (i j : Site E) (Z : E) (t : ℝ) : Prop
    extends Sight f i j t where
  base : i.foot Z = Z
  stable : f.Stable (offset i j Z) t

structure Local (i j : Site E) (Z : E) (t r s : ℝ) : Prop where
  pr : 0 < r
  position : |s| * ‖j.u-i.u‖ ≤ 2*tol*r*t
  near : ‖offset i j Z‖ ≤ tol*r*t

theorem apart_le (i j : Site E) (Z : E) (s : ℝ) :
    ‖apart i j Z s‖ ≤ ‖offset i j Z‖ + |s| * ‖j.u-i.u‖ := by
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (offset i j Z) (s • (j.u-i.u))

theorem Local.bound (a : Local i j Z t r s) : ‖apart i j Z s‖ ≤ 3*tol*r*t := by
  linarith only [apart_le i j Z s,a.near,a.position,mul_nonneg (abs_nonneg s) (norm_nonneg (j.u-i.u))]

/-- Motion along the line is charged only by the angle between the two
directions. The identity uses unit length on both lines. -/
theorem along_change (i j : Site E) :
    2 * |inner ℝ j.u (j.u-i.u)| = ‖j.u-i.u‖ * ‖j.u-i.u‖ := by
  have q : 2 * inner ℝ j.u (j.u-i.u) = ‖j.u-i.u‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,j.unit,i.unit]
    ring
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,q,abs_of_nonneg (sq_nonneg _),sq]

namespace Pair
variable (h : Pair f i j Z t)
include h

theorem transverse : t*‖offset i j Z‖ ≤ 3*|view f t (offset i j Z)| :=
  Departure.transverse h.right.near (offset_orth h.base j) h.stable h.pt h.top

theorem linear (s : ℝ) : t*‖apart i j Z s‖ ≤
    3*(|view f t (offset i j Z)|+|s| * view f t (j.u-i.u)) := by
  linarith only [h.transverse,mul_le_mul_of_nonneg_left h.toSight.spread (abs_nonneg s),
    mul_le_mul_of_nonneg_left (apart_le i j Z s) h.pt.le]

theorem square (a : Local i j Z t r s) : ‖apart i j Z s‖^2 ≤
    r*(|view f t (offset i j Z)|+|s| * view f t (j.u-i.u))/100 := by
  have u := mul_le_mul_of_nonneg_right a.bound (norm_nonneg (apart i j Z s))
  have v := mul_le_mul_of_nonneg_left (h.linear s) a.pr.le
  unfold tol at u
  linarith only [u,v,sq_nonneg ‖apart i j Z s‖]

theorem actual (w : |x| ≤ tol*t) (s : ℝ) :
    |inner ℝ (apart i j Z s) (f.V t x) -
      (view f t (offset i j Z)+s*view f t (j.u-i.u))| ≤
        (|view f t (offset i j Z)|+|s| * view f t (j.u-i.u))/100 := by
  have v := error (f:=f) w h.transverse
  have d := error (p:=j.u-i.u) (f:=f) w (by rw [abs_of_pos h.pos]; exact h.toSight.spread)
  rw [abs_of_pos h.pos] at d
  have g := mul_le_mul_of_nonneg_left d (abs_nonneg s)
  rw [← abs_mul] at g
  rw [apart,inner_add_left,real_inner_smul_left,add_sub_add_comm,← mul_sub]
  exact (abs_add_le ..).trans (by linarith only [v,g])

theorem diff (a : Local i j Z t r (travel i Z X))
    (ray : Ray f i X t x r) :
    r*view f t (j.u-i.u)/4 ≤ extra i j Z X ∧
    extra i j Z X ≤ 3*r*view f t (j.u-i.u) := by
  have v := ray.along j
  rw [chord i j Z X,inner_add_right,real_inner_smul_right,j.direction_sq,mul_one] at v
  have e : inner ℝ j.u (offset i j Z) = 0 := by
    rw [real_inner_comm]; exact offset_orth h.base j
  rw [apart,inner_add_right,e,real_inner_smul_right] at v
  have d := mul_le_mul_of_nonneg_right a.position (norm_nonneg (j.u-i.u))
  have z := mul_le_mul_of_nonneg_left h.toSight.spread ray.pr.le
  have g : |travel i Z X * inner ℝ j.u (j.u-i.u)| ≤ 3*tol*r*view f t (j.u-i.u) := by
    rw [abs_mul]
    linarith only [d,mul_le_mul_of_nonneg_left z (by norm_num [tol] : 0 ≤ tol),
      congrArg (fun p => |travel i Z X| *p) (along_change i j)]
  have t₀ := h.toSight.actual ray.narrow
  unfold tol at g
  constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,z,v,mul_pos ray.pr h.pos,
    mul_le_mul_of_nonneg_left t₀.1 ray.pr.le,mul_le_mul_of_nonneg_left t₀.2 ray.pr.le]

end Pair

end
end Voronoi.Departure
