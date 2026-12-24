import Voronoi.Opposite.Margin
import Voronoi.Soft.View

/-!
# The view from the smaller diameter controls the upper test
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

namespace Test
variable (b : Test S a M T i x u)
include b

theorem ordered (p : Chords.Mixed S c i x y) (q : Chords.Mixed S c j x y)
    (cap : angle S i j x ≤ 1) (reach : ‖S.Q i u-S.Q j x‖ ≤ T) (small : S.d i ≤ S.d j) :
    angle S i j x ≤ (mass S i+mass S j)/(M*(a i*S.d i)) := by
  have v := b.strong q.hit.mem q.hit.left cap reach
  have l := mul_le_mul_of_nonneg_right (Soft.center p) p.ma.le
  have r := mul_le_mul_of_nonneg_right (Soft.center q) q.ma.le
  rw [p.moment] at l
  rw [q.moment] at r
  have h := (pow_le_pow_left₀ p.pd.le small 2).trans r
  have g : 0 ≤ angle S i j x := norm_nonneg _
  rw [le_div_iff₀ (mul_pos b.pm (mul_pos b.pa b.pd))]
  apply le_of_mul_le_mul_left _ (mul_pos b.pr (S.positive_r _ q.hit.mem))
  linarith only [v,mul_le_mul_of_nonneg_left l (S.positive_r _ q.hit.mem).le,
    mul_le_mul_of_nonneg_left h b.pr.le,
    mul_nonneg (mul_pos (mul_pos b.pm (mul_pos b.pa b.pd))
      (mul_pos b.pr (S.positive_r _ q.hit.mem))).le g]

/-- At the top of two paths one estimate in the order of the
diameters controls the entire turn, including its sign. -/
theorem views (p : Chords.Mixed S c i x y) (q : Chords.Mixed S c j x y)
    (cap : angle S i j x ≤ 1) (reach : ‖S.Q i u-S.Q j x‖ ≤ T) (small : S.d i ≤ S.d j) :
    Chords.change S i j ≤ 2*aperture S i+2*aperture S j +
      (mass S i+mass S j)/(M*(a i*S.d i)) := by
  have t := norm_sub_le_norm_sub_add_norm_sub (view S i) (normal S i x) (view S j)
  have f := norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j x) (view S j)
  rw [norm_sub_rev (normal S j x) (view S j)] at f
  rw [← ShortPairs.angle] at f
  unfold Chords.change
  linarith only [b.ordered p q cap reach small,f,t,Soft.close p,Soft.close q]

end Test

end
end Voronoi.Opposite
