import Voronoi.Soft.Offset

/-!
# Testing the displaced foot of a short neighbor
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open ShortPairs
variable {w : Finset S.label → ℝ}

theorem at_foot (S : Sample R3 χ) (i j : Finset S.label) (x u : S.label) :
    inner ℝ (normal S j x) (offset S i x u) ≤
      inner ℝ (normal S j x) (offset S j x u) + ‖S.Q i x-S.Q j x‖*slope S j x u := by
  rw [← sub_le_iff_le_add',← inner_sub_right,offset,offset,sub_sub_sub_comm,inner_sub_right]
  have zero : inner ℝ (normal S j x) (S.Q i x-S.Q j x) = 0 := by
    rw [Travel.travel,inner_smul_right,real_inner_comm,normal_orth,mul_zero]
  rw [zero,sub_zero]
  have le := Aspect.station (S.L u) (S.Q i x) (S.Q j x)
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,(S.L u).unit,mul_one,Real.norm_eq_abs] at le
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,
    inner_smul_right,real_inner_comm]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right le (abs_nonneg _)))

theorem support (mj : j ∈ S.M) (mx : x ∈ j) (u : S.label) :
    inner ℝ (normal S j x) (offset S j x u) ≤ size S j x u ^ 2 / (2*S.r j) := by
  have v := Aspect.test mj mx u ((S.L u).station (S.Q j x))
  rw [le_div_iff₀ (by have := S.positive_r _ mj; positivity),mul_comm,← norm_offset]
  exact v

namespace Chord
variable (b : Chord S a K i x u)
include b

theorem own :
    |inner ℝ (axis S i x u) (normal S i x)| ≤
      ShortPairs.length S i x u*rate S i x u / size S i x u := by
  have d := Aspect.loss b.hit.mem b.hit.left b.hit.right (S.Q i x)
  have f : ‖(S.L u).foot (S.Q i x)-S.Q i u‖ ≤ ShortPairs.length S i x u := by
    rw [length_comm]
    have w := Visits.closer (S.L u) (S.Q i x) (S.X i)
    rw [dist_eq_norm,dist_eq_norm] at w
    exact w
  have l := pow_le_pow_left₀ (norm_nonneg _) f 2
  have g : ‖offset S i x u‖ ≤ ShortPairs.length S i x u :=
    (norm_offset _ _ _ _).le.trans (size_le _ _ _ _)
  have h := pow_le_pow_left₀ (norm_nonneg _) g 2
  rw [le_div_iff₀ b.wide,mul_comm,← abs_of_pos b.wide,← abs_mul,b.dot]
  apply le_of_mul_le_mul_left _ b.pr
  rw [mul_left_comm _ (ShortPairs.length S i x u),rate_mul b.hit,← abs_of_pos b.pr,← abs_mul]
  unfold offset at *
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [d,l,h,
    sq_nonneg ‖(S.L u).foot (S.Q i x)-S.Q i u‖,sq_nonneg ‖(S.L u).foot (S.Q i x)-S.Q i x‖]

end Chord

end
end Voronoi.Soft
