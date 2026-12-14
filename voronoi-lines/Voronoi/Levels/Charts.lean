import Voronoi.Levels.Choice

/-!
# Coordinates on distinct and coincident foot bisectors
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

noncomputable def gap (L : α → Site R3) (i j : α) (y : R3) :=
  (L i).score y - (L j).score y

noncomputable def side (L : α → Site R3) (x : R3) (i j : α) (s : Bool) (y : R3) :=
  inner ℝ (axisSum L i j s) (y-x)

theorem side_of_tie (c : (L i).foot x = (L j).foot x)
    (e : (L i).score y = (L j).score y) : ∃ s, side L x i j s y = 0 := by
  rcases abs_eq_abs.mp ((foot_tie c).mp e) with a|a
  · exact ⟨false,by simp [side,axisSum,inner_sub_left,a]⟩
  · exact ⟨true,by simp [side,axisSum,inner_add_left,a]⟩

attribute [local fun_prop] ContDiffAt.inner

theorem gap_grad (L : α → Site R3) (x : R3) (i j : α) :
    Gradient (Levels.gap L i j) x (force L x i j) := by
  refine ⟨(score_cont _).sub (score_cont _),?_,?_⟩
  · unfold gap Site.score Site.station
    fun_prop
  · rintro Y w rfl d
    exact (L i).gap_deriv _ d

theorem side_grad (L : α → Site R3) (x : R3) (i j : α) (s : Bool) :
    Gradient (side L x i j s) x (axisSum L i j s) := by
  refine ⟨by unfold side; fun_prop,by unfold side; fun_prop,?_⟩
  intro Y w _ d
  exact (innerSL ℝ (axisSum L i j s)).hasFDerivAt.comp_hasDerivAt _ (d.sub_const x)

theorem Ready.triple_box (h : Ready L o x) (t : Triple L U x) (q : Order3 U) :
    Nonempty (Box o x (Levels.gap L q.i q.j) (Levels.gap L q.i q.k)) := by
  refine box_of_gradient (gap_grad _ _ _ _) (gap_grad _ _ _ _) ?_ (h.gap _ _ _)
  intro a b
  obtain ⟨d,r,s⟩ := q.solve_two t (-a) (-b)
  refine ⟨d,?_,?_⟩
  · rw [force,← neg_sub,inner_neg_left,r,neg_neg]
  · rw [force,← neg_sub,inner_neg_left,s,neg_neg]

theorem sum_ne (lines : Distinct L) (c : Coincide L T x i j) (s : Bool) :
    axisSum L i j s ≠ 0 := by
  have h := lines i j c.ne x c.eq
  intro a
  have e := congrArg (fun u => inner ℝ u (L j).u) a
  cases s
  · simp only [axisSum,Bool.false_eq_true,if_false,inner_sub_left,Site.direction_sq,
      inner_zero_left] at e
    simp [sub_eq_zero.mp e] at h
  · simp only [axisSum,if_true,inner_add_left,Site.direction_sq,inner_zero_left] at e
    simp [show inner ℝ (L i).u (L j).u = -1 by linarith only [e]] at h

theorem Ready.plane_box (h : Ready L o x) (lines : Distinct L)
    (t : x ∈ ties L T) (c : Coincide L T x i j) (hk : k ∈ T)
    (n : (L i).foot x ≠ (L k).foot x) (s : Bool) :
    Nonempty (Box o x (side L x i j s) (Levels.gap L i k)) := by
  refine box_of_gradient (side_grad _ _ _ _ _) (gap_grad _ _ _ _)
    (plane (w:=(L i).residual x) (sum_ne lines c s) ?_ ?_) (h.shared _ _ _ _)
  · unfold axisSum
    split_ifs <;> simp only [inner_add_left,inner_sub_left,Site.residual_orth,c.orth,add_zero,sub_zero]
  · rw [force,(L i).tie_dot _ _ (t _ c.left _ hk)]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr n))))
      (by norm_num)

end Voronoi.Levels
