import Voronoi.Flips.Feet

/-!
# A fixed fraction of the contact diameter is transverse
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

variable {G : ℝ → R3}

theorem pt_ct {x y z : ℝ → ℝ} (a : ContinuousAt x 0) (b : ContinuousAt y 0)
    (c : ContinuousAt z 0) :
    ContinuousAt (fun δ => pt (x δ) (y δ) (z δ)) 0 := by
  have E : ContinuousAt (fun δ => fun i : Fin 3 => pt (x δ) (y δ) (z δ) i) 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i
    · exact a
    · exact b
    · exact c
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp E

theorem unit_ct (M : α → Poles.Motion) (η : α → ℝ) (i : α) :
    ContinuousAt (fun δ => ((vary M η δ i).line δ).u) 0 := by
  let D := fun δ => pt (δ*(vary M η δ i).b) (δ*(vary M η δ i).d) 1
  have C : ContinuousAt D 0 := by
    unfold D vary
    apply pt_ct <;> fun_prop
  have d : D 0 ≠ 0 := fun h => one_ne_zero (congrArg (fun p : R3 => p 2) h)
  exact (C.norm.inv₀ (norm_ne_zero_iff.mpr d)).smul C

theorem contact_ct (M : α → Poles.Motion) (η : α → ℝ) (i : α) (c : ContinuousAt G 0) :
    ContinuousAt (fun δ => contact (vary M η δ i) δ (G δ)) 0 := by
  have B : ContinuousAt (fun δ => base (vary M η δ i) (G δ)) 0 := by
    unfold base Poles.Motion.x Poles.Motion.y vary
    apply pt_ct <;> fun_prop
  have W : ContinuousAt (fun δ => side (G δ)) 0 := by
    unfold side
    apply pt_ct <;> fun_prop
  have D := unit_ct M η i
  exact B.add ((D.inner (W.sub B)).smul D)

theorem across_ct (M : α → Poles.Motion) (η : α → ℝ) (i j : α) (c : ContinuousAt G 0) :
    ContinuousAt (fun δ => across (vary M η δ i) (vary M η δ j) δ (G δ)) 0 := by
  have B := (contact_ct M η j c).sub (contact_ct M η i c)
  have D := unit_ct M η i
  exact B.sub ((D.inner B).smul D)

theorem base_dist (M : α → Poles.Motion) (t : ℝ) (p : Plane) (i j : α) :
    ‖base (M j) (vec t p)-base (M i) (vec t p)‖ = dist (atTime M j t) (atTime M i t) := by
  apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [← real_inner_self_eq_norm_sq,inner_pt,coords]
  simp [base,vec,atTime]
  ring

/-- Pick two sites realizing the diameter before lifting. We compare
their transverse separation with every pair of original winners. -/
theorem wide (η : α → ℝ) (c : ContinuousAt G 0) (e : G 0 = vec t p)
    (pos : 0 < dist (atTime M j t) (atTime M i t))
    (h : dist (atTime M k t) (atTime M l t) ≤ dist (atTime M j t) (atTime M i t)) :
    ∀ᶠ δ in 𝓝 (0:ℝ),
    1/2 * dist ((sites M η δ k).foot (stretch δ (G δ))) ((sites M η δ l).foot (stretch δ (G δ))) ≤
      ‖(sites M η δ i).residual ((sites M η δ j).foot (stretch δ (G δ)))‖ := by
  have E := (continuousAt_const (y:=(1:ℝ)/2)).mul ((contact_ct M η k c).sub
    (contact_ct M η l c)).norm
  have F := (across_ct M η i j c).norm
  filter_upwards [E.eventually_lt F (by
    simp only [Pi.mul_apply,e,vary_zero,zero_contact,zero_across,base_dist]
    linarith)] with δ w
  rw [sites,sites,sites,sites,dist_eq_norm,foot,foot,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,residual,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left w.le (norm_nonneg _)

end
end Voronoi.Flips
