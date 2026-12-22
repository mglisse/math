import Voronoi.Ribbon.Turn

/-!
# A single nearby contact of a much larger sphere forces a turn
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

def jump (M : ℝ) : ℝ := 10000000000*M

theorem jump_large (z : 1 ≤ M) : 10000000000 ≤ jump M := by
  unfold jump
  linarith only [z]

namespace Patch
variable (w₀ : Patch S c M θ h)
include w₀

theorem standard (p : Pose S i) (a : x ∈ i) : Bill S h (50000*mass S i) i x := by
  have b : h ≤ S.d i := by linarith only [w₀.small _ p.mem,w₀.ph]
  refine ⟨p,a,w₀.off _ p.mem _ a,?_,?_⟩ <;> rw [mul_left_comm,p.moment]
  · linarith only [pow_le_pow_left₀ w₀.ph.le b 2,sq_nonneg (S.d i)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (p.size _ a) 2,sq_nonneg (S.d i)]

theorem cost (p : Pose S i) (t : Pose S j) (a : x ∈ i) (b : u ∈ j)
    (tiny : ‖S.Q j u‖ ≤ S.d i) (ord : ‖S.X i‖ ≤ ‖S.X j‖) :
    ‖S.X j‖*(aim S j x)^2 ≤ 200000*mass S i+4*h*‖view S i-view S j‖ := by
  have e := w₀.standard p a
  have z : ‖S.Q j u‖^2 ≤ ‖S.X i‖*(50000*mass S i) := by
    rw [mul_left_comm,p.moment]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) tiny 2,sq_nonneg (S.d i)]
  linarith only [e.drift_bound (advance e t b (w₀.off _ t.mem _ b) ord z)]

theorem lower (p : Pose S i) (t : Pose S j) (a : x ∈ i) (b : u ∈ j)
    (short : ‖S.Q i x‖ ≤ S.d i/100) (tiny : ‖S.Q j u‖ ≤ S.d i)
    (ord : jump M*‖S.X i‖ ≤ ‖S.X j‖) :
    M*mass S i ≤ h*‖view S i-view S j‖ := by
  unfold jump at ord
  by_contra! deny
  have high := mul_le_mul_of_nonneg_right w₀.big p.length.le
  have large := mul_le_mul_of_nonneg_right w₀.big p.ma.le
  have aim_low (z : S.label) (hz : z ∈ i) : aim S j z ≤ aperture S i/100 := by
    have e := w₀.cost p t hz b tiny (by linarith only [ord,p.length,high])
    have m : ‖S.X i‖*aperture S i^2 = mass S i := by rw [mass,sq,← mul_assoc,p.spread]
    have s : 0 ≤ aim S j z := abs_nonneg _
    by_contra! big
    have r := pow_le_pow_left₀ (by linarith only [p.ap] : 0 ≤ aperture S i/100) big.le 2
    linarith only [mul_le_mul_of_nonneg_left r (mul_pos (by linarith only [w₀.big] : 0 < M) p.length).le,
      mul_le_mul_of_nonneg_right ord (sq_nonneg (aim S j z)),e,congrArg (M*·) m,deny,p.ma,large]
  obtain ⟨y,hy,far⟩ := Pin.distant p.mem
  have ne : x ≠ y := by rintro rfl; linarith only [short,far,p.pd]
  have z : S.Hit i x y := ⟨p.mem,a,hy,ne⟩
  have g : Visit S (1/10) i x y := by
    refine ⟨p,z,by norm_num,by norm_num,?_,?_,?_⟩
    · linarith only [short]
    · linarith only [far,p.pd]
    linarith only [w₀.off _ p.mem _ hy,w₀.small _ p.mem]
  have r : θ*‖view S i-view S j‖ ≤ aperture S i/100 := by
    apply le_of_mul_le_mul_left _ (mul_pos (by linarith only [w₀.big] : 0 < M) p.pd)
    unfold mass at deny
    linarith only [deny,mul_le_mul_of_nonneg_right (w₀.side _ p.mem) (norm_nonneg (view S i-view S j))]
  have d := (abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (view S i-view S j)).trans
    (mul_le_mul_of_nonneg_right (w₀.turn z) (norm_nonneg _))
  rw [inner_sub_right] at d
  have e : |inner ℝ ((S.L y).u-(S.L x).u) (view S j)| ≤ aim S j y+aim S j x := by
    rw [inner_sub_left]
    exact abs_sub _ _
  linarith only [g.diff,(abs_sub_abs_le_abs_sub _ _).trans d,r,e,aim_low x a,aim_low y hy,p.ap]

end Patch

end
end Voronoi.Ribbon

