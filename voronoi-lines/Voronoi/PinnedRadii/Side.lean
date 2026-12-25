import Voronoi.Opposite.Turn
import Voronoi.ShortPairs.Lower
import Voronoi.ShortPairs.Origin
import Voronoi.Chords.Ratios
import Voronoi.Soft.View

/-!
# The transverse width seen from a fixed small contact
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a b d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f g : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}

theorem span (p : Mixed S c i x y) :
    3*c*S.d i ≤ ShortPairs.length S i x y ∧ ShortPairs.length S i x y ≤ S.d i := by
  refine ⟨?_,Aspect.span p.hit.mem p.hit.left p.hit.right⟩
  unfold ShortPairs.length
  linarith only [p.big,p.tiny,norm_le_norm_sub_add (S.Q i y) (S.Q i x),mul_pos p.pc p.pd]

theorem side (p : Mixed S c i x y) (l : Low S c x y i) :
    ‖ShortPairs.side S i x y‖ ≤ 3*slope S x y*S.d i := by
  have a := (abs_le.mp (ShortPairs.arm_shift S i y x)).1
  have b := (abs_le.mp (leg_near S y x)).2
  rw [slope_symm] at a b
  rw [show width S y x = width S x y from norm_sub_rev _ _] at b
  have z : ‖S.Q i y‖+‖(S.L y).p‖ ≤ 2*S.d i := by
    linarith only [p.off,norm_le_norm_sub_add (S.Q i y) (S.Q i x),Soft.tiny p,
      mul_le_mul_of_nonneg_right p.cap p.pd.le,
      Aspect.span p.hit.mem p.hit.left p.hit.right,p.pd]
  unfold Low at l
  linarith only [a,b,l,mul_le_mul_of_nonneg_left z p.ps.le,
    mul_le_mul_of_nonneg_right p.unit_sq (mul_pos p.ps p.pd).le,mul_pos p.ps p.pd]

end
end Voronoi.PinnedRadii
