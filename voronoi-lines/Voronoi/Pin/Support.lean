import Voronoi.Pin.View

/-!
# Support inequalities in the dual of the stretched metric
-/

namespace Voronoi.Pin

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

/-- The measuring map costs θ on the transverse component of a functional. -/
theorem dual {W : R3} (p : 0 < θ) (n₀ : ‖N‖ = 1) (u₀ : ‖U‖ = 1)
    (near : ‖U-N‖ ≤ θ) (h : dist (stretch N θ X) (stretch N θ Y) ≤ d) :
    inner ℝ W (X-Y) ≤ (|inner ℝ U W|+2*θ*‖W‖)*d := by
  have t := (expanded p _ _).trans h
  rw [dist_eq_norm] at t
  have f := (perpendicular p _ _).trans (mul_le_mul_of_nonneg_left h p.le)
  have l : ‖Height.h U (X-Y)‖ ≤ 2*θ*d := by
    linarith only [Bundle.projection u₀ n₀ (X-Y),f,mul_le_mul near t (norm_nonneg _) p.le]
  have z := (real_inner_le_norm (Height.h U W) (Height.h U (X-Y))).trans
    (mul_le_mul (Height.h_bound u₀ W) l (norm_nonneg _) (norm_nonneg _))
  have a := (le_abs_self (Height.z U W * Height.z U (X-Y))).trans_eq (abs_mul _ _)
  have b := a.trans (mul_le_mul_of_nonneg_left ((Height.z_bound u₀ _).trans t) (abs_nonneg _))
  rw [Height.alt U W] at b
  rw [Height.dot u₀ W (X-Y),Height.alt U W]
  linarith only [z,b]

theorem pressure (p : Pose S i) (m : j ∈ S.M) (h : x ∈ i) (n : y ∈ j)
    (ord : 2*‖S.X i‖ ≤ ‖S.X j‖) (a : ‖S.Q j y‖ ≤ ‖S.Q i x‖) :
    ‖S.Q i x‖^2-‖S.Q j y‖^2 ≤
      4*‖S.X i‖*inner ℝ (view S i-view S j) (S.Q i x-S.Q j y) := by
  have pj : 0 < ‖S.X j‖ := by linarith only [p.length,ord]
  have low := Guard.support p.mem p.length h j y
  have high := Guard.support m pj n i x
  rw [← neg_sub (S.Q i x),inner_neg_right] at high
  have r : 4*‖S.X i‖*inner ℝ (view S j) (S.Q i x-S.Q j y) ≤ ‖S.Q i x‖^2-‖S.Q j y‖^2 := by
    rcases le_total 0 (inner ℝ (view S j) (S.Q i x-S.Q j y)) with l|l
    · linarith only [high,mul_le_mul_of_nonneg_right ord l]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) a _))
  rw [inner_sub_left]
  linarith only [low,r]

theorem distant (m : i ∈ S.M) : ∃ v ∈ i, S.d i/2 ≤ ‖S.Q i v‖ := by
  obtain ⟨x,h,y,t,e⟩ := (S.s.mark _ m).attained
  change dist (S.Q i x) (S.Q i y) = S.d i at e
  rw [dist_eq_norm] at e
  by_cases z : S.d i/2 ≤ ‖S.Q i x‖
  · exact ⟨x,h,z⟩
  exact ⟨y,t,by linarith only [e,z,norm_sub_le (S.Q i x) (S.Q i y)]⟩

theorem separation (p : Cone τ θ N S) (l : Pose S i) (m : j ∈ S.M) (h : x ∈ i)
    (n : u ∈ j) (ord : 2*‖S.X i‖ ≤ ‖S.X j‖)
    (tiny : ‖S.Q j u‖ ≤ S.d i/10)
    (near : dist (stretch N θ (S.Q i x)) (stretch N θ (S.Q j u)) ≤ S.d i) :
    aperture S i/100 ≤ aim S i x+aim S j x+2*θ*‖view S i-view S j‖ := by
  obtain ⟨v,hv,far⟩ := distant l.mem
  have a := pressure l m hv n ord (by linarith only [tiny,l.pd,far])
  have b := dual (W:=view S i-view S j) p.pt p.unit (S.L x).unit (p.close l.mem h)
    ((dist_triangle _ _ _).trans (add_le_add (p.upper i l.mem v hv x h) near))
  have z : |inner ℝ (S.L x).u (view S i) - inner ℝ (S.L x).u (view S j)| ≤
      aim S i x + aim S j x := abs_sub _ _
  rw [← inner_sub_right] at z
  have g := b.trans (mul_le_mul_of_nonneg_right (add_le_add_left z _)
    (add_nonneg l.pd.le l.pd.le))
  have q := l.pd
  apply le_of_mul_le_mul_left _ (mul_pos l.length q)
  have e := congrArg (· * S.d i) l.spread
  linarith only [e,a,mul_le_mul_of_nonneg_left g l.length.le,
    pow_le_pow_left₀ (by positivity) far 2,pow_le_pow_left₀ (norm_nonneg _) tiny 2,
    sq_nonneg (S.d i)]

end
end Voronoi.Pin
