import Voronoi.Stretch.Third

/-!
# A second length forced by the missing partner
-/

namespace Voronoi.Stretch

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}

namespace Probe
variable (p : Probe S i j x y u κ)
include p

theorem turn :
    κ*length S j x y ≤ 10*(S.r j*Chords.slope S x u*angle S i j x) ∧
    S.r j*Chords.slope S x u*angle S i j x ≤ 100*(κ*length S j x y) := by
  have r := S.positive_r _ p.finish.mem
  have b := gap_slope S i j x u
  rw [norm_sub_rev (S.L x).u,← Chords.slope] at b
  have g := Opposite.axes p.third p.finish.mem p.finish.left p.aligned p.cap
  constructor
  · linarith only [p.old.1,p.late,mul_le_mul_of_nonneg_left b r.le,
      mul_pos p.pos (length_pos p.finish)]
  linarith only [p.old.2,p.late,mul_le_mul_of_nonneg_left g r.le,
    mul_pos p.pos (length_pos p.finish)]

/-- Both sides of the comparison refer to the first mark alone,
except for the length of the returning chord. -/
theorem size :
    κ*‖side S i x y‖ ≤ 3200*Chords.slope S x u*length S j x y ∧
    Chords.slope S x u*length S j x y ≤ 400*κ*‖side S i x y‖ := by
  have g := Chords.slope_nonneg S x u
  constructor
  · apply le_of_mul_le_mul_right _ (length_pos p.finish)
    linarith only [mul_le_mul_of_nonneg_right p.turn.1 p.positive.le,
      mul_le_mul_of_nonneg_left p.estimate.2 g]
  apply le_of_mul_le_mul_right _ (length_pos p.finish)
  linarith only [mul_le_mul_of_nonneg_right p.turn.2 p.positive.le,
    mul_le_mul_of_nonneg_left p.estimate.1 g]

theorem unique_scale (q : Probe S i k x y u κ) :
    length S j x y ≤ 1280000*length S k x y := by
  have pos : 0 < Chords.slope S x u := by
    rcases (Chords.slope_nonneg S x u).eq_or_lt with e|e
    · have h := p.turn.1
      rw [← e,mul_zero,zero_mul,mul_zero] at h
      exact ((mul_pos p.pos (length_pos p.finish)).not_ge h).elim
    exact e
  apply le_of_mul_le_mul_left _ pos
  linarith only [p.size.2,q.size.1]

end Probe

end
end Voronoi.Stretch
