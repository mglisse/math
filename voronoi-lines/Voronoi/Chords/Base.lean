import Voronoi.Bundle.Estimate
import Voronoi.Copies.Information

/-!
# Two scales at a repeated edge
-/

namespace Voronoi.Chords

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Bundle Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

/-- The line directions have already been oriented into one cap. -/
def slope (S : Sample R3 χ) (x y : S.label) := ‖(S.L y).u-(S.L x).u‖
def spanVec (S : Sample R3 χ) (x y : S.label) := (S.L x).p-(S.L y).p
def width (S : Sample R3 χ) (x y : S.label) := ‖spanVec S x y‖
def axis (S : Sample R3 χ) (x y : S.label) := Frame.direction (spanVec S x y)
def change (S : Sample R3 χ) (i j : Finset S.label) := ‖view S i-view S j‖

theorem slope_nonneg (S : Sample R3 χ) (x y : S.label) : 0 ≤ slope S x y := norm_nonneg _

theorem slope_pos (S : Sample R3) {x y : S.label} (d : x ≠ y) : 0 < slope S x y := by
  have a := (S.skew.angle y x d.symm).2
  exact norm_sub_pos_iff.mpr (by
    intro e
    rw [e,real_inner_self_eq_norm_sq,(S.L x).unit] at a
    norm_num at a)

theorem slope_symm (S : Sample R3 χ) (x y : S.label) : slope S x y = slope S y x :=
  norm_sub_rev _ _

theorem change_symm (S : Sample R3 χ) (i j : Finset S.label) :
    change S i j = change S j i := norm_sub_rev _ _

theorem rotation (a : Pose S i) (b : Pose S j)
    (_d : x ≠ y) (l : slope S x y ≤ 1) (cap : change S i j ≤ 1) :
    slope S x y * change S i j ≤
      16*(aim S i x+aim S i y+aim S j x+aim S j y) := by
  rcases (slope_nonneg S x y).eq_or_lt with w|w
  · rw [← w,zero_mul]
    unfold aim
    positivity
  have k := axes (S.L y).unit (S.L x).unit one_pos w
    (one_mul _).le l a.unit b.unit cap
  rw [div_one] at k
  unfold aim
  unfold change
  linarith only [k]

theorem dip (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    inner ℝ (spanVec S x y) (view S i) - inner ℝ (spanVec S x y) (view S j) ≤
      width S x y * change S i j := by
  rw [← inner_sub_right]
  exact real_inner_le_norm _ _

theorem dist_sq (p : Pose S i) :
    ‖S.X i‖ * aperture S i ^ 2 = mass S i := by
  rw [sq,← mul_assoc,p.spread,mass]

theorem young (p : Pose S i) (r : ℝ) :
    2*S.d i*r ≤ mass S i + ‖S.X i‖*r^2 := by
  rw [← dist_sq p,← p.spread]
  linarith only [mul_nonneg p.length.le (sq_nonneg (aperture S i-r))]

/-- At the mixed pairs the two offsets are both small on the ordinary
diameter scale. The smaller of their difference and the angular scale
times the diameter can be arbitrarily smaller still. -/
structure Mixed (S : Sample R3 χ) (c : ℝ) (i : Finset S.label) (x y : S.label) : Prop
    extends Visit S c i x y where
  turn : slope S x y ≤ 1

namespace Mixed
variable (p : Mixed S c i x y)
include p

theorem pw : 0 < width S x y := by
  have e := (real_inner_le_norm (spanVec S x y) (view S i))
  rw [p.unit,mul_one] at e
  have z := mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) (pow_pos p.pc 2)) p.ma
  unfold width spanVec at *
  linarith only [p.offset_pos,e,z]

theorem left : ‖(S.L x).p‖ ≤ c/10*S.d i := ((S.L x).sizes _).1.trans p.tiny

theorem narrow : width S x y ≤ S.d i := by
  unfold width spanVec
  linarith only [norm_sub_le (S.L x).p (S.L y).p,p.left,p.off,p.pd,
    mul_le_mul_of_nonneg_right p.cap p.pd.le]

theorem angle : 2*c*aperture S i ≤ slope S x y :=
  p.diff.trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [p.unit,mul_one]; rfl))

theorem ps : 0 < slope S x y :=
  (mul_pos (mul_pos (by norm_num) p.pc) p.ap).trans_le p.angle

theorem axis_unit : ‖axis S x y‖ = 1 := Frame.dir_unit p.pw

theorem axis_dot (W : R3) :
    width S x y * inner ℝ (axis S x y) W = inner ℝ (spanVec S x y) W := by
  rw [← real_inner_smul_left]
  exact congrArg (fun z => inner ℝ z W) (Frame.dir_eq p.pw).symm

end Mixed

end
end Voronoi.Chords
