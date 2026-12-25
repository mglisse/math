import Voronoi.ChordSpeed.Thin

/-!
# A fixed fraction of the length along the second line
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

theorem Base.symm (p : Base S T i x y) : Base S T i y x := by
  refine ⟨p.mem,p.right,p.left,?_,?_,?_,?_,?_⟩ <;> rw [flip]
  · exact p.pos
  · exact p.short
  · exact p.other
  · exact p.width
  rw [norm_sub_rev]
  exact p.lines

theorem Base.station (p : Base S T i x y) :
    span S i x y ≤ 2*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)| := by
  have b : 100*‖Height.h (S.L y).u (S.Q i x-S.Q i y)‖ ≤ span S i x y := by
    apply le_of_mul_le_mul_left _ (show 0 < T by linarith only [p.short,p.pos])
    linarith only [p.other,mul_le_mul_of_nonneg_right p.short p.pos.le,sq_nonneg (span S i x y)]
  have h := norm_add_le (Height.h (S.L y).u (S.Q i x-S.Q i y))
    (Height.z (S.L y).u (S.Q i x-S.Q i y) • (S.L y).u)
  rw [Height.split,norm_smul,(S.L y).unit,mul_one,Real.norm_eq_abs,norm_sub_rev,Height.alt,
    ← neg_sub (S.Q i y),inner_neg_right,abs_neg] at h
  rw [← neg_sub (S.Q i y)] at b
  change span S i x y ≤ _ at h
  linarith only [h,b,p.pos]

theorem upper :
    |inner ℝ (S.L y).u (S.Q i y-S.Q i x)| ≤ span S i x y := by
  simpa only [span,(S.L y).unit,one_mul] using abs_real_inner_le_norm (S.L y).u (S.Q i y-S.Q i x)

end
end Voronoi.ChordSpeed
