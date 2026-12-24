import Voronoi.Cylinder.Hit

/-!
# Both outside edges on the path pass the test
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

theorem near (h : Contact f O S c b Y s y R) : ‖c.foot O-O‖ ≤ S := by
  rw [norm_sub_rev]
  exact (foot_le c O Y).trans h.first

theorem left (h : Contact f O S a b X t x r)
    (low : 4*A ≤ t) (high : 4*t ≤ B) (lc : c.score X < a.score X) (ld : d.score X < a.score X)
    (tilt : Axial.Tilt f g (4*A) cap) (axis : g.e = c.u)
    (ab : Sight f a b t) (cb : Sight f c b t) (ac : view f t a.u ≤ view f t c.u)
    (next : t ≤ s) (seen : Contact f O S c b Y s y R) (last : Pair f c b (c.foot O) s) :
    Trial g (c.foot O) S a b c d (Cylinder.spread c b a) A B := by
  obtain ⟨hit,mid⟩ := h.earlier ab cb (by rw [Axial.view_sub,Axial.view_sub]; linarith only [ac])
    next seen last
  have pb : 0 < ‖b.u-c.u‖ := by
    refine norm_pos_iff.mpr (fun z => cb.pos.ne ?_)
    rw [z,Axial.view_eq,inner_zero_left]
  refine h.hit low high lc ld tilt seen.near (h.reverse_origin ab seen.near hit)
    (by linarith only [hit,mul_pos pos h.pw]) ?_ (at_axis axis).2
    (add_pos_of_pos_of_nonneg pb (norm_nonneg _)) ?_
  · rw [Site.residual,foot_foot,sub_self,norm_zero]
    linarith only [mul_pos pos h.pw]
  have tr := norm_sub_le_norm_sub_add_norm_sub a.u b.u c.u
  rw [norm_sub_rev a.u b.u] at tr
  unfold Cylinder.spread
  linarith only [mid,h.spread ab,mul_le_mul_of_nonneg_left tr h.ps.le]

theorem right (h : Contact f O S c d X t x r)
    (low : 4*A ≤ t) (high : 4*t ≤ B) (lb : b.score X < c.score X) (la : a.score X < c.score X)
    (tilt : Axial.Tilt f g (4*A) cap) (axis : g.e = c.u)
    (cd : Sight f c d t) (cb : Sight f c b t) (bd : view f t b.u ≤ view f t d.u)
    (next : t ≤ s) (seen : Contact f O S c b Y s y R) (last : Pair f c b (c.foot O) s) :
    Trial g (c.foot O) S c d b a (Cylinder.spread c b d) A B := by
  obtain ⟨hit,mid⟩ := h.earlier cd cb (by rw [Axial.view_sub,Axial.view_sub]; linarith only [bd])
    next seen last
  have pb : 0 < ‖b.u-c.u‖ := by
    refine norm_pos_iff.mpr (fun z => cb.pos.ne ?_)
    rw [z,Axial.view_eq,inner_zero_left]
  have z : ‖c.residual (c.foot O)‖ = 0 := by rw [Site.residual,foot_foot,sub_self,norm_zero]
  refine h.hit low high lb la tilt seen.near (by linarith only [z,mul_pos pos h.pw])
    (h.origin cd seen.near (by linarith only [z,mul_pos pos h.pw]))
    (by linarith only [hit,mul_pos pos h.pw]) ?_
    (add_pos_of_pos_of_nonneg pb (norm_nonneg _)) ?_
  · rw [axis,sub_self,norm_zero]
    exact add_nonneg pb.le (norm_nonneg _)
  unfold Cylinder.spread
  linarith only [mid,h.spread cd,mul_pos pos h.pw]

end Contact

end
end Voronoi.Cylinder
