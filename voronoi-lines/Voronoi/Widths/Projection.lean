import Voronoi.Soft.Shift
import Voronoi.Bundle.Frames

/-!
# Projecting onto a shared short partner at a different station
-/

namespace Voronoi.Widths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder ShortPairs Soft
variable {o : Bool} {a₁ b₁ h : ℝ}

/-- The dot product at the first contact uses the true length of the
short chord, independently of the size of its transverse component. -/
theorem own (b : S.Hit i x y) :
    S.r i * |inner ℝ (normal S i x) (offset S i x y)| ≤ length S i x y ^ 2 := by
  have d := Aspect.loss b.mem b.left b.right (S.Q i x)
  have f : ‖(S.L y).foot (S.Q i x)-S.Q i y‖ ≤ length S i x y := by
    rw [length_comm]
    have w := Visits.closer (S.L y) (S.Q i x) (S.X i)
    rw [dist_eq_norm,dist_eq_norm] at w
    exact w
  have l := pow_le_pow_left₀ (norm_nonneg _) f 2
  have g : ‖offset S i x y‖ ≤ length S i x y :=
    (norm_offset _ _ _ _).le.trans (size_le _ _ _ _)
  have h := pow_le_pow_left₀ (norm_nonneg _) g 2
  rw [← abs_of_pos (S.positive_r _ b.mem),← abs_mul]
  unfold offset at *
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [d,l,h,
    sq_nonneg ‖(S.L y).foot (S.Q i x)-S.Q i y‖,sq_nonneg ‖(S.L y).foot (S.Q i x)-S.Q i x‖]

theorem travel (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    |inner ℝ (normal S i x) (offset S j x y) - inner ℝ (normal S i x) (offset S i x y)| ≤
      ‖S.Q i x-S.Q j x‖ * slope S i x y := by
  rw [← inner_sub_right,offset,offset,sub_sub_sub_comm,inner_sub_right]
  have zero : inner ℝ (normal S i x) (S.Q j x-S.Q i x) = 0 := by
    rw [Travel.travel,inner_smul_right,real_inner_comm,normal_orth,mul_zero]
  rw [zero,sub_zero,norm_sub_rev (S.Q i x)]
  have le := Aspect.station (S.L y) (S.Q j x) (S.Q i x)
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs] at le
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,
    inner_smul_right,abs_mul,real_inner_comm]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

theorem shifted (b : S.Hit i x y) (j : Finset S.label) :
    S.r i * |inner ℝ (normal S i x) (offset S j x y)| ≤
      (length S i x y + ‖S.Q i x-S.Q j x‖) * length S i x y := by
  have g := travel S i j x y
  have u := abs_sub_abs_le_abs_sub (inner ℝ (normal S i x) (offset S j x y))
    (inner ℝ (normal S i x) (offset S i x y))
  have p := mul_le_mul_of_nonneg_left (u.trans g) (S.positive_r _ b.mem).le
  have q := mul_le_mul_of_nonneg_left (slope_size b.mem x y).1 (norm_nonneg (S.Q i x-S.Q j x))
  linarith only [own b,p,q]

end
end Voronoi.Widths
