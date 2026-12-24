import Voronoi.Envelope
import Voronoi.Exponent.Orient

/-!
# Choosing a pair of feet joined by a common perpendicular
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

/-- The feet may coincide when the lines meet. -/
structure Balanced (a b : Site R3) (O : R3) : Prop where
  tie : a.score O = b.score O
  first : inner ℝ a.u (a.foot O-b.foot O) = 0
  second : inner ℝ b.u (a.foot O-b.foot O) = 0

def middle (U V : R3) := (2:ℝ)⁻¹ • (U+V)

theorem midpoint (u v : ℝ)
    (l : inner ℝ a.u (a.atStation u-b.atStation v) = 0)
    (h : inner ℝ b.u (a.atStation u-b.atStation v) = 0) :
    Balanced a b (middle (a.atStation u) (b.atStation v)) := by
  let O := middle (a.atStation u) (b.atStation v)
  have f : a.station O = u := by
    have e : inner ℝ a.u (a.atStation u) = u := a.station_at _
    rw [inner_sub_right] at l
    unfold Site.station O middle
    rw [real_inner_smul_right,inner_add_right]
    linarith
  have g : b.station O = v := by
    have e : inner ℝ b.u (b.atStation v) = v := b.station_at _
    rw [inner_sub_right] at h
    unfold Site.station O middle
    rw [real_inner_smul_right,inner_add_right]
    linarith
  have i : a.foot O = a.atStation u := by rw [Site.foot,f]
  have j : b.foot O = b.atStation v := by rw [Site.foot,g]
  change Balanced _ _ O
  refine ⟨?_,by rw [i,j,l],by rw [i,j,h]⟩
  have e : a.residual O+b.residual O = 0 := by
    rw [Site.residual,Site.residual,i,j]
    unfold O middle
    module
  apply sub_eq_zero.mp
  rw [Site.gap,e,inner_zero_right]
  norm_num

theorem balance (p : 0 ≤ inner ℝ a.u b.u) : ∃ O, Balanced a b O := by
  by_cases q : a.u = b.u
  · refine ⟨_,midpoint 0 0 ?_ ?_⟩
    · simp only [Site.atStation,zero_smul,add_zero,inner_sub_right,a.direction_orth]
      rw [q,b.direction_orth,sub_zero]
    · simp only [Site.atStation,zero_smul,add_zero,inner_sub_right,b.direction_orth]
      rw [← q,a.direction_orth,sub_zero]
  let c := inner ℝ a.u b.u
  have u : 0 < ‖a.u-b.u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr q))
  rw [norm_sub_sq_real,a.unit,b.unit] at u
  have cp : 0 < 1-c^2 := by
    have i : 0 < 1-c := by unfold c; linarith
    have j : 0 < 1+c := by unfold c; linarith
    nlinarith only [mul_pos i j]
  let v := (inner ℝ b.u a.p + inner ℝ a.u b.p*c)/(1-c^2)
  let t := inner ℝ a.u b.p+v*c
  have k : v*(1-c^2) = inner ℝ b.u a.p + inner ℝ a.u b.p*c :=
    div_mul_cancel₀ _ cp.ne'
  refine ⟨_,midpoint t v ?_ ?_⟩
  · simp only [Site.atStation,inner_sub_right,inner_add_right,real_inner_smul_right,
      Site.direction_orth,Site.direction_sq]
    unfold t c
    ring
  · simp only [Site.atStation,inner_sub_right,inner_add_right,real_inner_smul_right,
      Site.direction_orth,Site.direction_sq,real_inner_comm a.u b.u]
    unfold t
    unfold c at *
    linear_combination -k

end
end Voronoi.Bisectors
