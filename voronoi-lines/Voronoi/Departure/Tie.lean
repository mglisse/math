import Voronoi.Departure.Compare

/-!
# The two consequences of equality at a second line
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

theorem Sight.chord (h : Sight f i j t) (ray : Ray f i X t x r) :
    r*view f t (j.u-i.u) ≤ 2*‖j.foot X-i.foot X‖ := by
  have b := abs_real_inner_le_norm j.u (j.foot X-i.foot X)
  rw [ray.along j,j.unit,one_mul] at b
  linarith only [mul_le_mul_of_nonneg_left (h.actual ray.narrow).1 ray.pr.le,
    (abs_le.mp b).2]

theorem Local.of_travel (pr : 0 < r)
    (diverge : A * ‖j.u-i.u‖ ≤ 2)
    (limit : |s| ≤ A * (tol*r*t)) (pa : 0 < A)
    (near : ‖offset i j Z‖ ≤ tol*r*t) : Local i j Z t r s := by
  have pos := (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans limit) pa)
  exact ⟨pr,by linarith only [mul_le_mul_of_nonneg_right limit (norm_nonneg (j.u-i.u)),
    mul_le_mul_of_nonneg_right diverge pos],near⟩

namespace Pair
variable (h : Pair f i j Z t)
include h

theorem small_tie (ray : Ray f i X t x r) (tie : j.score X = i.score X)
    (s : |travel i Z X| ≤ K) (l : ‖j.foot X-i.foot X‖ ≤ K)
    (v : Local i j Z t r (travel i Z X)) :
    |view f t (offset i j Z)| ≤ 30*K*view f t (j.u-i.u) := by
  refine (h.angle v ray tie).trans (mul_le_mul_of_nonneg_right ?_ h.pos.le)
  linarith only [s,l,h.toSight.chord ray]

theorem scaled_offset (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (tie : j.score X = i.score X) (pos : 0 < A) (scale : A * view f t (j.u-i.u) ≤ t) :
    A * ‖offset i j Z‖ ≤ 30*(|travel i Z X|+r*view f t (j.u-i.u)) := by
  have w := add_nonneg (abs_nonneg (travel i Z X)) (mul_pos ray.pr h.pos).le
  apply le_of_mul_le_mul_left _ h.pt
  linarith only [mul_le_mul_of_nonneg_left h.transverse pos.le,
    mul_le_mul_of_nonneg_left (h.angle a ray tie) pos.le,mul_le_mul_of_nonneg_left scale w]

theorem long_offset (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (tie : j.score X = i.score X) :
    ‖offset i j Z‖ ≤ 30*(|travel i Z X|+r*view f t (j.u-i.u)) := by
  have w := add_nonneg (abs_nonneg (travel i Z X)) (mul_pos ray.pr h.pos).le
  apply le_of_mul_le_mul_left _ h.pt
  linarith only [h.transverse,h.angle a ray tie,mul_le_mul_of_nonneg_left h.toSight.upper w]

theorem long_chord (a : Local i j Z t r (travel i Z X)) (ray : Ray f i X t x r)
    (tie : j.score X = i.score X) :
    ‖j.foot X-i.foot X‖ ≤ 33*(|travel i Z X|+r*view f t (j.u-i.u)) := by
  have p := mul_pos ray.pr h.pos
  have e := h.diff a ray
  have d := norm_sub_le j.u i.u
  rw [j.unit,i.unit] at d
  rw [chord i j Z X]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,j.unit,mul_one,abs_of_nonneg (by linarith only [e.1,p])]
  linarith only [e.2,h.long_offset a ray tie,apart_le i j Z (travel i Z X),
    mul_le_mul_of_nonneg_left d (abs_nonneg (travel i Z X)),abs_nonneg (travel i Z X)]

end Pair

end
end Voronoi.Departure
