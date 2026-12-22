import Voronoi.Switches.Height

/-!
# Why the two vertical lines keep height as a coordinate
-/

namespace Voronoi.Switches

open Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {L B : β → Site R3} {S T : Finset β} {p q : R3}
variable {P : α → Polynomial ℝ} {i k l : α} {j : Fin m}

def order (j : Fin m) (i : α) : Order3 (group j i) where
  i := .inl j.castSucc
  j := .inl j.succ
  k := .inr i
  ij := fun eq => axis_ne _ (Sum.inl.inj eq)
  ik := by simp
  jk := by simp
  list := by ext; simp [group]

theorem area_eq (P : α → Polynomial ℝ) (ε : ℝ) (p : R3) :
    area (order j i) (family m P ε) p = ε^2 * (tilted (P i) ε).foot p 1 := by
  simp only [area,order,family_left,family_right,family_extra,axis_foot,
    PiLp.sub_apply,pt_x,pt_y]
  ring

/-- If the third foot were in the vertical plane y = 0, its horizontal
abscissa would lie between those of the two axes. -/
theorem between {F : Site R3} {s : ℝ}
    (eq : (axis s).score p = F.score p)
    (mid : p 0 = s + t/2) (pos : 0 ≤ t) (flat : F.foot p 1 = 0) :
    F.foot p 0 ∈ Icc s (s+t) := by
  have q : ‖F.residual p‖^2 = ‖(axis s).residual p‖^2 := by rw [Site.distance,Site.distance,eq]
  rw [axis_sq,← real_inner_self_eq_norm_sq,inner_pt] at q
  simp only [Site.residual,PiLp.sub_apply,flat,sub_zero,mid] at q
  have b : (F.foot p 0-s-t/2)^2 ≤ (t/2)^2 := by nlinarith [sq_nonneg (p 2-F.foot p 2)]
  have l := le_of_sq_le_sq b (by positivity)
  have r := le_of_sq_le_sq (a:=-(F.foot p 0-s-t/2)) (by rw [neg_sq]; exact b)
    (by positivity : 0 ≤ t/2)
  exact ⟨by linarith,by linarith⟩

theorem upright (P : α → Polynomial ℝ) (j : Fin m) (i : α) :
    ∀ᶠ ε in 𝓝 (0:ℝ), 0 < ε → ∀ p : R3, Weak (family m P ε) (group j i) p →
      area (order j i) (family m P ε) p ≠ 0 := by
  let f (z : ℝ × ℝ) := 1+z.1*(A (P i)+Cubics.B (P i)*z.2)
  let r : ℝ := j.val
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ s ∈ Icc r (r+1), 0 < f (ε,ε^2*s) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro z _
    have c : Continuous (fun w : ℝ × ℝ => f (w.1,w.1^2*w.2)) := by unfold f; fun_prop
    exact continuousAt_const.eventually_lt (c.continuousAt (x:=(0,z))) (by simp [f])
  filter_upwards [h] with ε g pe p w
  rw [area_eq]
  refine mul_ne_zero (by positivity) ?_
  intro e
  have q := (weak_tests pe w).1
  have eq := w.tied (.inl j.castSucc) (by simp [group]) (.inr i) (by simp [group])
  rw [family_left,family_extra] at eq
  have mid : p 0 = ε^2*r+ε^2/2 := by
    have := congrArg (fun y : R3 => y 0) q.symm
    simp only [point,pt_x] at this
    rw [this]; unfold r; ring
  have a := between eq mid (by positivity) e
  obtain ⟨s,t⟩ := tilt_foot (a:=A (P i)) (b:=Cubics.B (P i))
    (c:=C (P i)) (d:=D (P i)) (ε:=ε) p
  simp only [tilted,t,pt_x,pt_y] at a e
  have y : s / ε^2 ∈ Icc r (r+1) := by
    rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact ⟨by linarith [a.1],by linarith [a.2]⟩
  have pos := g _ y
  unfold f at pos
  rw [mul_div_cancel₀ _ (by positivity : ε^2 ≠ 0)] at pos
  exact pos.ne' e

end
end Voronoi.Switches
