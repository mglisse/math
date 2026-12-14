import Voronoi.Exponent.Geometry

/-!
# Support inequalities for the height of a winning center

In §8.4 only the two actual wins are needed. Their large and small
feet give two opposite inequalities for the vertical change. No
continuation of a tie away from the witnesses is assumed here.
-/

namespace Voronoi.Exponent.Height

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y N D W L Q U : E} {i j k l : Site E} {r b c δ M : ℝ}

noncomputable def z (N : E) : E →L[ℝ] ℝ := innerSL ℝ N
noncomputable def h (N : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (z N).smulRight N

theorem alt (N X : E) : z N X = inner ℝ N X := rfl
theorem horizontal (N X : E) : h N X = X - z N X • N := rfl

theorem split (N X : E) : h N X + z N X • N = X := sub_add_cancel _ _

theorem right (unit : ‖N‖ = 1) (X : E) : z N (h N X) = 0 := by
  rw [horizontal,map_sub,map_smul,alt N N,real_inner_self_eq_norm_sq,unit]
  simp

theorem dot (unit : ‖N‖ = 1) (X Y : E) :
    inner ℝ X Y = inner ℝ (h N X) (h N Y) + z N X*z N Y := by
  have a := congrArg (fun v => inner ℝ v Y) (split N X)
  have b := congrArg (fun v => inner ℝ (h N X) v) (split N Y)
  simp only [inner_add_left,real_inner_smul_left,← alt N] at a
  change inner ℝ (h N X) (h N Y + z N Y • N) = inner ℝ (h N X) Y at b
  rw [inner_add_right,real_inner_smul_right,real_inner_comm N (h N X),← alt N,right unit] at b
  linarith only [a,b]

theorem normSq (unit : ‖N‖ = 1) (X : E) :
    ‖X‖^2 = ‖h N X‖^2 + (z N X)^2 := by
  simpa only [real_inner_self_eq_norm_sq,pow_two] using dot unit X X

theorem support (i : Site E) (X Y : E) :
    inner ℝ (Y-X) (i.foot X) ≤ i.score Y-i.score X := by
  have p := i.power_at Y (i.station X)
  rw [← Site.foot] at p
  rw [inner_sub_left]
  linarith only [p,i.power X,sq_nonneg (i.station X-i.station Y)]

theorem pressure (x : l.score X ≤ j.score X) (y : j.score Y ≤ l.score Y) :
    inner ℝ (Y-X) (j.foot X-l.foot Y) ≤ 0 := by
  have a := support l Y X
  rw [← neg_sub Y X,inner_neg_left] at a
  rw [inner_sub_right]
  linarith only [support j X Y,a,x,y]

/-- The error is measured per unit horizontal displacement. -/
structure Approx (N D L : E) (r : ℝ) : Prop where
  pos : 0 < z N D
  error : ‖h N D+z N D • L‖ ≤ z N D*r

theorem Approx.upper (a : Approx N D L r) (unit : ‖N‖ = 1)
    (comparison : inner ℝ W D ≤ 0) :
    z N W ≤ inner ℝ (h N W) L + r*‖h N W‖ := by
  rw [dot unit] at comparison
  have e := (abs_real_inner_le_norm (h N W) (h N D+z N D • L)).trans
    (mul_le_mul_of_nonneg_left a.error (norm_nonneg _))
  rw [inner_add_right,real_inner_smul_right] at e
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [comparison,(abs_le.mp e).1]

/-- Both sides of (37). The labels at X are i,j and those at Y
are l,k, with j and k the two large ones. -/
theorem sandwich {R : E} {s : ℝ} (unit : ‖N‖ = 1)
    (jx : l.score X ≤ j.score X) (ly : j.score Y ≤ l.score Y)
    (ky : i.score Y ≤ k.score Y) (ix : k.score X ≤ i.score X)
    (a : Approx N (j.foot X-l.foot Y) L r)
    (b : Approx N (k.foot Y-i.foot X) R s) :
    inner ℝ (h N (Y-X)) R - s*‖h N (Y-X)‖ ≤ z N (Y-X) ∧
    z N (Y-X) ≤ inner ℝ (h N (Y-X)) L + r*‖h N (Y-X)‖ := by
  refine ⟨?_,a.upper unit (pressure jx ly)⟩
  have e := b.upper unit (pressure ky ix)
  rw [← neg_sub Y X,map_neg,map_neg,norm_neg,inner_neg_left] at e
  linarith only [e]

/-- Conversion to (37) from the component estimates. D denotes
the large foot minus the small foot at the other witness. Q is
the reference large foot and L its negative horizontal-to-vertical
ratio. -/
theorem approximate (pb : 0 < b) (pc : 0 < c) (err : 0 ≤ δ)
    (low : c*b^2 ≤ z N D) (size : b*‖L‖ ≤ M)
    (eq : h N Q + z N Q • L = 0)
    (dh : ‖h N D-h N Q‖ ≤ δ*b) (dz : |z N D-z N Q| ≤ δ*b^2) :
    Approx N D L (δ*(1+M)/(c*b)) := by
  have p := (show 0 < c*b^2 by positivity).trans_le low
  have mm := (mul_nonneg pb.le (norm_nonneg L)).trans size
  refine ⟨p,?_⟩
  have a := norm_add_le (h N D-h N Q) ((z N D-z N Q) • L)
  rw [norm_smul,Real.norm_eq_abs] at a
  have e : h N D-h N Q+(z N D-z N Q) • L = h N D+z N D • L := by
    rw [sub_smul,sub_add_sub_comm,eq,sub_zero]
  rw [e] at a
  have zerr := (mul_le_mul_of_nonneg_right dz (norm_nonneg L)).trans
    (show δ*b^2*‖L‖ ≤ δ*b*M by
      linarith only [mul_le_mul_of_nonneg_left size (show 0 ≤ δ*b by positivity)])
  have lower := mul_le_mul_of_nonneg_right low (show 0 ≤ δ*(1+M)/(c*b) by positivity)
  have ident : c*b^2*(δ*(1+M)/(c*b)) = δ*b+δ*b*M := by field_simp
  linarith only [a,dh,zerr,lower,ident]

end Voronoi.Exponent.Height
