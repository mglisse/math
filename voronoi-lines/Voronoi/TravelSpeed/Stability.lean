import Voronoi.ChordSpeed.Chord

/-!
# The reference normal still sees the chord
-/

namespace Voronoi.TravelSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}
variable {M R p q : ℝ}

theorem transverse (p : Base S T i x y) (g : Visit S T i j x) :
    1000*S.r i*inner ℝ (normal S i x-normal S j x) (S.Q i y-S.Q i x) ≤ span S i x y^2 := by
  let V := Height.h (S.L x).u (S.Q i y-S.Q i x)
  have e := (mul_le_mul_of_nonneg_right g.close (norm_nonneg V)).trans p.width
  have b := real_inner_le_norm (normal S i x-normal S j x) V
  dsimp only [V] at b e
  rw [Height.horizontal] at e
  rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
    real_inner_comm (S.L x).u,inner_sub_right (S.L x).u,normal_orth,normal_orth] at b
  linarith only [e,mul_le_mul_of_nonneg_left b (S.positive_r _ p.mem).le]

theorem pressure (p : Base S T i x y) (g : Visit S T i j x) :
    0 ≤ inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
  have a := transverse p g
  rw [inner_sub_left] at a
  have b := chord p.mem p.left p.right
  change _ = span S i x y^2 at b
  apply nonneg_of_mul_nonneg_right _ (S.positive_r _ p.mem)
  linarith only [a,b,sq_nonneg (span S i x y)]

theorem parallel (p : Base S T i x y) (g : Visit S T i j x) :
    1000*S.r i*|inner ℝ (S.L y).u (normal S i x)-inner ℝ (S.L y).u (normal S j x)| ≤
      8*span S i x y := by
  have e := (mul_le_mul_of_nonneg_right g.close (norm_nonneg _)).trans p.lines
  have b := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (normal S i x-normal S j x)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,normal_orth,normal_orth,sub_self,sub_zero] at b
  linarith only [e,mul_le_mul_of_nonneg_left b (S.positive_r _ p.mem).le]

end
end Voronoi.TravelSpeed
