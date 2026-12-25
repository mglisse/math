import Voronoi.PoleShift.Tall

/-!
# A chord loses at most a factor two under horizontal projection
-/

namespace Voronoi.PoleShift

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder HighLists
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {K B γ ξ D : ℝ} {M N O P Q : R3}
variable {I I' : Finset S.label} {l l' : S.label}

namespace Close
variable (c : Close S I N K)
include c

theorem one_side (a : l ∈ I) (b : l' ∈ I) :
    z N (S.Q I l-S.Q I l') ≤ ‖S.Q I l-S.Q I l'‖/2 := by
  have p := S.positive_r _ c.mem
  have good : 0 ≤ inner ℝ (normal S I l) (S.Q I l'-S.Q I l) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) p)
    rw [Breadth.chord c.mem a b]
    exact sq_nonneg _
  have small : ‖normal S I l-N‖ ≤ 1/2 :=
    (c.turn a).trans ((div_le_iff₀ p).mpr (by linarith only [c.big,c.large]))
  have h := (real_inner_le_norm (normal S I l-N) (S.Q I l'-S.Q I l)).trans
    (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  rw [inner_sub_left] at h
  rw [← neg_sub,map_neg,norm_neg,alt]
  linarith only [h,good]

theorem chord (a : l ∈ I) (b : l' ∈ I) :
    ‖S.Q I l-S.Q I l'‖ ≤ 2*‖Height.h N (S.Q I l)-Height.h N (S.Q I l')‖ := by
  have e : |z N (S.Q I l-S.Q I l')| ≤ ‖S.Q I l-S.Q I l'‖/2 := by
    refine abs_le.mpr ⟨?_,c.one_side a b⟩
    rw [← neg_sub,map_neg,norm_neg]
    exact neg_le_neg (c.one_side b a)
  let Y := S.Q I l-S.Q I l'
  have u := norm_add_le (Height.h N Y) (z N Y • N)
  rw [Height.split,norm_smul,Real.norm_eq_abs,c.unit,mul_one] at u
  rw [← map_sub]
  linarith only [u,e]

end Close

end
end Voronoi.PoleShift
