import Voronoi.Cylinder.Contact

/-!
# The last observation controls the middle pair at every earlier slope
-/

namespace Voronoi.Cylinder

open Exponent Departure
open Axial (view)
open scoped Classical
noncomputable section

variable {f g : Frame R3} {a b c d i j k l : Site R3}
variable {O Z X Y P Q u v : R3}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}

namespace Contact
variable (h : Contact f O S i j X t x r)
include h

theorem travel_bound (near : ‖Z-O‖ ≤ S) : |travel i Z X| ≤ 2*S := by
  refine (travel_from i Z X).trans ?_
  have n := norm_sub_le_norm_sub_add_norm_sub (i.foot X) O Z
  rw [norm_sub_rev O Z] at n
  linarith only [h.first,near,n]

theorem origin (a : Sight f i j t) (near : ‖Z-O‖ ≤ S)
    (base : ‖i.residual Z‖ ≤ 400*slack*(r*t)) :
    ‖j.residual Z‖ ≤ 500*slack*(r*t) := by
  linarith only [offset_from i j Z X,h.chord,base,h.spread a,
    mul_le_mul_of_nonneg_right (h.travel_bound near) (norm_nonneg (j.u-i.u)),mul_pos pos h.pw]

theorem reverse_origin (a : Sight f i j t) (near : ‖Z-O‖ ≤ S)
    (base : ‖j.residual Z‖ ≤ 400*slack*(r*t)) :
    ‖i.residual Z‖ ≤ 500*slack*(r*t) := by
  have move : |travel j Z X| ≤ 2*S := by
    refine (travel_from j Z X).trans ?_
    have n := norm_sub_le_norm_sub_add_norm_sub (j.foot X) O Z
    rw [norm_sub_rev O Z] at n
    linarith only [h.last,near,n]
  have z := offset_from j i Z X
  rw [norm_sub_rev (i.foot X),norm_sub_rev i.u] at z
  linarith only [z,h.chord,base,h.spread a,
    mul_le_mul_of_nonneg_right move (norm_nonneg (j.u-i.u)),mul_pos pos h.pw]

theorem later (a : Pair f i j (i.foot O) t) :
    t*‖j.residual (i.foot O)‖ ≤ 90*S*view f t (j.u-i.u) := by
  have m : |travel i (i.foot O) X| ≤ S := by
    rw [travel_norm,foot_foot,← travel_norm]
    exact (travel_from i O X).trans h.first
  have close : ‖i.foot O-O‖ ≤ S := by
    rw [norm_sub_rev]
    exact (foot_le i O X).trans h.first
  have small : ‖j.residual (i.foot O)‖ ≤ 500*slack*(r*t) := by
    refine h.origin a.toSight close ?_
    rw [Site.residual,foot_foot,sub_self,norm_zero]
    linarith only [mul_pos pos h.pw]
  have eq : ‖offset i j (i.foot O)‖ = ‖j.residual (i.foot O)‖ := by
    rw [offset,foot_foot,norm_sub_rev]; rfl
  have size := mul_le_mul_of_nonneg_right (show 500*slack ≤ tol from
    by linarith only [margin,Cylinder.small,tiny,pos]) h.pw.le
  have z : Local i j (i.foot O) t r (travel i (i.foot O) X) := by
    refine ⟨h.pr,?_,?_⟩
    · linarith only [size,h.spread a.toSight,mul_pos pos h.pw,
        mul_le_mul_of_nonneg_right m (norm_nonneg (j.u-i.u))]
    rw [eq]
    linarith only [small,size]
  have short := h.chord.trans ((mul_le_of_le_one_left h.pw.le one).trans h.reach)
  have w := a.transverse
  rw [eq] at w
  linarith only [w,a.small_tie h.toRay h.tie m short z]

/-- At the earlier sighting the outside edge spans the directions of c and b.
The projected gap of c and b grows at most linearly after this sighting. -/
theorem earlier (a : Sight f i j t) (z : Sight f c b t)
    (le : view f t (b.u-c.u) ≤ view f t (j.u-i.u))
    (next : t ≤ s) (seen : Contact f O S c b Y s y R) (last : Pair f c b (c.foot O) s) :
    ‖b.residual (c.foot O)‖ ≤ 400*slack*(r*t) ∧ S*‖b.u-c.u‖ ≤ 6*slack*(r*t) := by
  have low := (mul_le_mul_of_nonneg_left le h.ps.le).trans (h.projection a)
  have w := forward next h.pt z.slope
  rw [abs_of_pos z.pos,abs_of_pos last.pos] at w
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos h.pt last.pt)
    linarith only [mul_le_mul_of_nonneg_left w h.ps.le,mul_le_mul_of_nonneg_left low last.pt.le,
      mul_le_mul_of_nonneg_left (seen.later last) h.pt.le,
      mul_pos (mul_pos h.pt last.pt) (mul_pos pos h.pw)]
  · apply le_of_mul_le_mul_left _ h.pt
    linarith only [low,mul_le_mul_of_nonneg_left z.spread h.ps.le]

end Contact

end
end Voronoi.Cylinder
