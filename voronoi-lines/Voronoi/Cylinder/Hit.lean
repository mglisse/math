import Voronoi.Cylinder.Axis

/-!
# Turning the observations into two bounded selections
-/

namespace Voronoi.Cylinder

open Exponent Departure
open Axial (view)
open scoped Classical
noncomputable section

variable {f g : Frame R3} {a b c d i j k l : Site R3}
variable {O Z X Y P Q u v : R3}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}

def Trial (g : Frame R3) (Z : R3) (S : ℝ) (i j k l : Site R3) (η A B : ℝ) :=
  ∃ t ∈ Set.Icc A B, ∃ r x,
    Axial.Hit g (i.inUnits Z 1) (j.inUnits Z 1) (k.inUnits Z 1) (l.inUnits Z 1)
      η (1000*tolerance) t r x ∧ Axial.Limit (4*S) η (1000*tolerance) t r x

theorem Contact.hit (h : Contact f O S i j X t x r)
    (low : 4*A ≤ t) (high : 4*t ≤ B) (lk : k.score X < i.score X) (ll : l.score X < i.score X)
    (tilt : Axial.Tilt f g (4*A) cap)
    (near : ‖Z-O‖ ≤ S) (first : ‖i.residual Z‖ ≤ 500*slack*(r*t))
    (last : ‖j.residual Z‖ ≤ 500*slack*(r*t)) (middle : ‖k.residual Z‖ ≤ 500*slack*(r*t))
    (axis : ‖i.u-g.e‖ ≤ η) (ph : 0 < η) (budget : S*η ≤ 18*slack*(r*t)) :
    Trial g Z S i j k l η A B := by
  have n := tilt.north.trans (mul_le_mul_of_nonneg_left low
    (by have := cap_pos; positivity))
  obtain ⟨s,m,ρ,y,e,pr,b,z,L⟩ :=
    h.coords n tilt.east near first
      ((mul_le_mul_of_nonneg_left axis h.ps.le).trans budget) ph budget
  have offset {i : Site R3} (v : ‖i.residual Z‖ ≤ 500*slack*(r*t)) :
      ‖(i.inUnits Z 1).p‖ ≤ 1000*tolerance*ρ*s := by
    have d : ‖i.residual Z‖ ≤ 1000*tolerance*ρ*s := by
      linarith only [v,z,mul_le_mul_of_nonneg_right margin h.pw.le,
        mul_le_mul_of_nonneg_right small h.pw.le,mul_pos pos h.pw]
    simpa only [Site.inUnits,inv_one,one_smul,Site.residual,norm_sub_rev Z] using d
  refine ⟨s,⟨by linarith only [m.1,low],by linarith only [m.2,high]⟩,ρ,y,
    ⟨pr,b,offset first,offset last,offset middle,?_,?_,?_⟩,L⟩
  · rw [Angular.slice,Angular.slice,← e,← sub_eq_zero,Axial.score_sub,sub_eq_zero]
    exact h.tie
  · rw [Angular.slice,Angular.slice,← e,← sub_pos,Axial.score_sub,sub_pos]
    exact lk
  · rw [Angular.slice,Angular.slice,← e,← sub_pos,Axial.score_sub,sub_pos]
    exact ll

def spread (c i j : Site R3) := ‖i.u-c.u‖ + ‖j.u-c.u‖

theorem at_axis (eq : g.e = c.u) :
    ‖i.u-g.e‖ ≤ spread c i j ∧ ‖j.u-g.e‖ ≤ spread c i j := by
  rw [eq,spread]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩

theorem spread_bounds (ne : b.u ≠ c.u) (hc : ‖c.u-f.e‖ ≤ cap)
    (hb : ‖b.u-f.e‖ ≤ cap) (hi : ‖i.u-f.e‖ ≤ cap) :
    0 < spread c b i ∧ spread c b i ≤ 1000*tolerance := by
  have n := norm_sub_le_norm_sub_add_norm_sub b.u f.e c.u
  have m := norm_sub_le_norm_sub_add_norm_sub i.u f.e c.u
  rw [norm_sub_rev f.e] at n m
  unfold spread
  exact ⟨add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) (norm_nonneg _),
    by linarith only [n,m,hb,hc,hi,limit,tuned.pos]⟩

end
end Voronoi.Cylinder
