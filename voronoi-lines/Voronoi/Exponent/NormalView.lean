import Voronoi.Exponent.Angular

/-!
# Matching projected normals using two transverse coordinates
-/

namespace Voronoi.Exponent.Angular

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {c : Site E} {θ t r ρ : ℝ} {X : E}

/-- The station does not enter the normal estimates. -/
structure Aim (f : Frame E) (c : Site E) (ρ t : ℝ) (X : E) : Prop where
  pt : 0 < t
  ht : t ≤ 1
  pr : 0 < ρ
  n : inner ℝ X f.N = ρ
  d : inner ℝ X f.T = ρ*t
  foot : ∀ {w : E}, ‖w‖ = 1 → inner ℝ f.e w = 0 → |inner ℝ (c.foot X) w| ≤ ρ*t/1000

namespace Aim
variable (F : Aim f c ρ t X)
include F

theorem height :
    9*ρ/10 ≤ inner ℝ (c.residual X) f.N ∧
    inner ℝ (c.residual X) f.N ≤ 11*ρ/10 := by
  have b := abs_le.mp (F.foot f.normN f.eN)
  rw [Site.residual,inner_sub_left,F.n]
  constructor <;> linarith only [b.1,b.2,mul_le_mul_of_nonneg_left F.ht F.pr.le,F.pr]

theorem npos : 0 < inner ℝ (c.residual X) f.N := by
  linarith only [F.height.1,F.pr]

theorem ratio :
    3*t/4 ≤ f.slope (c.residual X) ∧
    f.slope (c.residual X) ≤ 5*t/4 := by
  have b := abs_le.mp (F.foot f.normT f.eT)
  have tt : ρ*t - inner ℝ (c.foot X) f.T =
      inner ℝ (c.residual X) f.T := by
    rw [Site.residual,inner_sub_left,F.d]
  unfold Frame.slope
  rw [le_div_iff₀ F.npos,div_le_iff₀ F.npos]
  constructor <;> linarith only [b.1,b.2,tt,
    mul_le_mul_of_nonneg_left F.height.1 F.pt.le,
    mul_le_mul_of_nonneg_left F.height.2 F.pt.le,mul_pos F.pr F.pt]

end Aim

theorem Aim.match_normal (h : Aim f c r θ X) (he : inner ℝ c.u f.e ≠ 0)
    (R : ℝ → ℝ) (Y : ℝ → E)
    (cont : ContinuousOn Y (Icc (θ/2) (2*θ)))
    (sel : ∀ t ∈ Icc (θ/2) (2*θ), Aim f c (R t) t (Y t))
    (large : ∀ t ∈ Icc (θ/2) (2*θ), 4*r ≤ R t) :
    ∃ t ∈ Icc (θ/2) (2*θ), ∃ k : ℝ, 1 ≤ k ∧
      c.residual (Y t) = k • c.residual X := by
  let g (t : ℝ) := c.residual (Y t)
  have hg : ContinuousOn g (Icc (θ/2) (2*θ)) := by
    unfold g Site.residual Site.foot Site.atStation Site.station
    fun_prop
  have hc : ContinuousOn (fun t => f.slope (g t)) (Icc (θ/2) (2*θ)) := by
    unfold Frame.slope
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => (sel t ht).npos.ne')
  have ord : θ/2 ≤ 2*θ := by linarith only [h.pt]
  have low : f.slope (g (θ/2)) ≤ f.slope (c.residual X) := by
    unfold g
    linarith only [(sel (θ/2) ⟨le_rfl,ord⟩).ratio.2,h.ratio.1,h.pt]
  have high : f.slope (c.residual X) ≤ f.slope (g (2*θ)) := by
    unfold g
    linarith only [(sel (2*θ) ⟨ord,le_rfl⟩).ratio.1,h.ratio.2,h.pt]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc ord hc ⟨low,high⟩
  have k := f.proportional he (c.residual_orth X)
    (c.residual_orth (Y t)) h.npos (sel t ht).npos eq.symm
  refine ⟨t,ht,_,?_,k⟩
  apply (le_div_iff₀ h.npos).mpr
  linarith only [h.height.2,(sel t ht).height.1,large t ht,h.pr]

end Voronoi.Exponent.Angular
