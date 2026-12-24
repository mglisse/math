import Voronoi.Soft.Shift

/-!
# The turn error is proportional to the direction gap of the short pair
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

namespace Chord
variable (b : Chord S a K i x u)
include b

theorem pin (h : 10000*K*s ≤ S.d i) (ps : 0 ≤ s) :
    s*Chords.slope S x u ≤ size S i x u / 10000 := by
  apply le_of_mul_le_mul_left _ b.pd
  have v := mul_le_mul_of_nonneg_right h b.wide.le
  have d := mul_le_mul_of_nonneg_left b.slow ps
  linarith only [v,d]

theorem nearby (h : 10000*K*s ≤ S.d i) (d : ‖S.Q i x-S.Q j x‖ ≤ s) :
    size S j x u ≤ 2*size S i x u := by
  have v := b.pin h ((norm_nonneg _).trans d)
  linarith only [v, size_shift S i j x u,b.wide,
    mul_le_mul_of_nonneg_left d (show 0 ≤ Chords.slope S x u from norm_nonneg _)]

theorem cost (mj : j ∈ S.M) (mx : x ∈ j)
    (h : 10000*K*s ≤ S.d i) (d : ‖S.Q i x-S.Q j x‖ ≤ s) :
    inner ℝ (normal S j x) (offset S i x u) ≤
      size S i x u * (2*size S i x u / S.r j) +
      s*rate S i x u + size S i x u*(angle S i j x/10000) := by
  have ps := (norm_nonneg _).trans d
  have r := S.positive_r _ mj
  have a : inner ℝ (normal S j x) (offset S j x u) ≤
      size S i x u * (2*size S i x u / S.r j) := by
    refine (support mj mx u).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) r]
    have w := pow_le_pow_left₀ (show 0 ≤ size S j x u from norm_nonneg _) (b.nearby h d) 2
    linarith only [mul_le_mul_of_nonneg_right w r.le]
  have z : slope S i x u ≤ rate S i x u := by
    apply le_of_mul_le_mul_left _ b.pr
    rw [rate_mul b.hit]
    exact (slope_size b.hit.mem x u).1
  have f : slope S j x u ≤ rate S i x u + Chords.slope S x u * angle S i j x := by
    have t := gap_slope S j i x u
    rw [ShortPairs.angle,norm_sub_rev (normal S j x),norm_sub_rev (S.L x).u] at t
    exact t.trans (add_le_add z le_rfl)
  have w := mul_le_mul d f (abs_nonneg _) ps
  have e := mul_le_mul_of_nonneg_right (b.pin h ps)
    (show 0 ≤ angle S i j x from norm_nonneg _)
  linarith only [at_foot S i j x u,w,e,a]

theorem cross (mj : j ∈ S.M) (mx : x ∈ j)
    (h : 10000*K*s ≤ S.d i) (d : ‖S.Q i x-S.Q j x‖ ≤ s) :
    inner ℝ (axis S i x u) (normal S j x) ≤ 2*size S i x u / S.r j +
      s*rate S i x u / size S i x u + angle S i j x/10000 := by
  apply le_of_mul_le_mul_left _ b.wide
  rw [b.dot,mul_add,mul_add,mul_div_cancel₀ _ b.wide.ne']
  exact b.cost mj mx h d

end Chord

end
end Voronoi.Soft
