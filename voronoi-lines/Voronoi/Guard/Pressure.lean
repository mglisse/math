import Voronoi.Nearby.Anchor
import Voronoi.Exponent.Advance

/-!
# A large ball arriving at a small contact must change the view
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {G : TestGraph S q} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

theorem support (m : i ∈ S.M) (pos : 0 < ‖S.X i‖) (h : x ∈ i) (j : Finset S.label) (y) :
    ‖S.Q i x‖^2-‖S.Q j y‖^2 ≤ 2*‖S.X i‖*inner ℝ (view S i) (S.Q i x-S.Q j y) := by
  have t := Sample.ball m h j y
  rw [norm_sub_sq_real,norm_sub_sq_real] at t
  rw [mul_assoc,← real_inner_smul_left,view,← Frame.dir_eq pos,inner_sub_right]
  linarith only [t]

theorem pressure (p : Pose S i) (m : j ∈ S.M) (h : x ∈ i) (n : y ∈ j)
    (ord : 2*‖S.X i‖ ≤ ‖S.X j‖) :
    ‖S.Q i x‖-‖S.Q j y‖ ≤ 4*‖S.X i‖*‖view S i-view S j‖ := by
  rcases le_or_gt ‖S.Q i x‖ ‖S.Q j y‖ with a|a
  · exact (sub_nonpos.mpr a).trans (by positivity)
  have pj : 0 < ‖S.X j‖ := by linarith only [p.length,ord]
  have low := support p.mem p.length h j y
  have high := support m pj n i x
  rw [← neg_sub (S.Q i x),inner_neg_right] at high
  have r : 4*‖S.X i‖*inner ℝ (view S j) (S.Q i x-S.Q j y) ≤ ‖S.Q i x‖^2-‖S.Q j y‖^2 := by
    rcases le_total 0 (inner ℝ (view S j) (S.Q i x-S.Q j y)) with l|l
    · linarith only [high,mul_le_mul_of_nonneg_right ord l]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans (sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg _) a.le _))
  have s := real_inner_le_norm (view S i-view S j) (S.Q i x-S.Q j y)
  rw [inner_sub_left] at s
  have e := s.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt a)
    (norm_nonneg (S.Q j y)))
  linarith only [low,r,mul_le_mul_of_nonneg_left e p.length.le]

theorem lower (p : Pose S i) (m : j ∈ S.M) (n : y ∈ j)
    (small : ‖S.Q j y‖ ≤ S.d i/10) (ord : 2*‖S.X i‖ ≤ ‖S.X j‖) :
    aperture S i/10 ≤ ‖view S i-view S j‖ := by
  obtain ⟨x,h,w,u,e⟩ := (S.s.mark _ p.mem).attained
  change dist (S.Q i x) (S.Q i w) = S.d i at e
  rw [dist_eq_norm] at e
  apply le_of_mul_le_mul_left _ p.length
  rw [← mul_div_assoc,p.spread]
  linarith only [pressure p m h n ord,pressure p m u n ord,norm_sub_le (S.Q i x) (S.Q i w),e,small]

end
end Voronoi.Guard
