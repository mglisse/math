import Voronoi.Opposite.Margin
import Voronoi.Opposite.Light
import Voronoi.Clusters.Shift

/-!
# Using the same test length at both ends and inside a path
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

theorem move (O : R3) : Test (S.inUnits O one_pos) a M T i x u := by
  refine ⟨⟨b.hit.mem,b.hit.left,b.hit.right,b.hit.ne⟩,b.pa,b.big,b.narrow,?_,?_,?_⟩
  · rw [Clusters.moved_len]
    exact b.short
  · rw [Clusters.moved_side]
    exact b.wide
  rw [Chords.moved_d]
  exact b.room

/-- This pays the bottom test for the opposite choice of pinned end.
The gap is the same at the two ends. -/
theorem covered (short : 1000000*ShortPairs.length S i x u ≤ T) :
    Covered S a i u x := by
  have v := length_pos b.hit
  have w : 1000000000000*a i*ShortPairs.length S i x u ≤ Chords.slope S x u*S.d i := by
    linarith only [b.room,mul_le_mul_of_nonneg_left short b.pa.le,
      mul_le_mul_of_nonneg_right b.big (mul_pos b.pa b.pt).le]
  unfold Covered
  rw [length_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) b.pd.le)
  unfold Chords.slope at w ⊢
  rw [norm_sub_rev (S.L x).u (S.L u).u]
  linarith only [mul_le_mul_of_nonneg_right w v.le]

omit b in
theorem reach (h : ShortPairs.length S i x u ≤ s) (d : ‖S.Q i x-S.Q j x‖ ≤ s)
    (room : 2*s ≤ T) : ‖S.Q i u-S.Q j x‖ ≤ T := by
  unfold ShortPairs.length at h
  linarith only [h,d,room,norm_sub_le_norm_sub_add_norm_sub (S.Q i u) (S.Q i x) (S.Q j x)]

end Test

end
end Voronoi.Opposite
