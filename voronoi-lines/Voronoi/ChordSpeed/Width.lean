import Voronoi.ChordSpeed.Residual

/-!
# Transverse error measured in the new chord length
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

theorem scale (p : 0 < D) (u : 1000000*D ≤ L) (v : |A| ≤ L+9*D) :
    D^2+|A| *(8*D) ≤ L^2 := by
  have a : 0 < L := by linarith only [p,u]
  have b : |A| ≤ 2*L := by linarith only [v,p,u]
  have c := mul_le_mul b (show 8*D ≤ L/4 by linarith only [p,u]) (by positivity) (by positivity)
  have e := pow_le_pow_left₀ p.le (show D ≤ L/2 by linarith only [p,u]) 2
  linarith only [c,e,sq_nonneg L]

theorem horizontal (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    Height.h (S.L x).u (S.Q j y-S.Q j x) =
    Height.h (S.L x).u (S.Q i y-S.Q i x) +
      step S i j y • Height.h (S.L x).u ((S.L y).u-(S.L x).u) := by
  have a : Height.h (S.L x).u (S.L x).u = 0 := by
    rw [Height.horizontal,Height.alt,real_inner_self_eq_norm_sq,(S.L x).unit,one_pow,one_smul,sub_self]
  have e : S.Q j y-S.Q j x = (S.Q i y-S.Q i x + step S i j y • ((S.L y).u-(S.L x).u)) +
      (step S i j y-step S i j x) • (S.L x).u := by
    rw [smul_sub,sub_smul,← Travel.travel,← Travel.travel]
    abel
  rw [e,map_add,map_add,map_smul,map_smul,a,smul_zero,add_zero]

theorem Out.width (t : Travel.Thin S T) (p : Out S T i j x y) :
    T*‖Height.h (S.L x).u (S.Q j y-S.Q j x)‖ ≤ span S j x y^2 := by
  rw [horizontal]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) t.pos.le).trans ?_
  rw [mul_add,norm_smul,Real.norm_eq_abs,mul_left_comm T |step S i j y|]
  have h := (mul_le_mul_of_nonneg_left (Height.h_bound (S.L x).unit _) t.pos.le).trans
    (t.lines _ p.left.first _ p.right.a _ p.left.a)
  refine (add_le_add (t.width _ p.left.first _ p.left.a _ p.right.a)
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))).trans ?_
  exact scale (S.positive_d _ p.left.first) (p.grew t)
    ((le_add_of_nonneg_right (abs_nonneg _)).trans (p.bound t))

end
end Voronoi.ChordSpeed
