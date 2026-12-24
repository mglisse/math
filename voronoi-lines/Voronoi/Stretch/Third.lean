import Voronoi.Stretch.Return

/-!
# The old third line at the new center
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

/-- The factor κ is the length of the chord to u divided by that to y
at the first mark. The second mark need not use u. -/
structure Probe (S : Sample R3 χ) (i j : Finset S.label) (x y u : S.label) (κ : ℝ) : Prop
    extends Move S i j x y where
  third : S.Hit i x u
  ratio : κ*length S i x y = length S i x u
  narrow : 10*‖side S i u x‖ ≤ length S i x u
  aligned : Chords.slope S x u ≤ 1
  cost : 10^10*‖side S i x u‖ ≤ κ^2*‖side S i x y‖
  reach : 10^4*‖S.Q i u-S.Q j x‖ ≤ κ*length S j x y

namespace Probe
variable (p : Probe S i j x y u κ)
include p

theorem pos : 0 < κ :=
  pos_of_mul_pos_left (p.ratio.symm ▸ length_pos p.third) (length_pos p.start).le

theorem share : κ*rate S i x y = rate S i x u := by
  unfold rate
  rw [← mul_div_assoc,p.ratio]

theorem old :
    κ*length S j x y ≤ 8*(S.r j*slope S i x u) ∧
    S.r j*slope S i x u ≤ 4*(κ*length S j x y) := by
  have t := rate_control p.third p.narrow
  have w := mul_le_mul_of_nonneg_left p.rates.1 p.pos.le
  have v := mul_le_mul_of_nonneg_left p.rates.2 p.pos.le
  have r := S.positive_r _ p.finish.mem
  rw [← rate_mul p.finish]
  constructor
  · have a : κ*rate S j x y ≤ 8*slope S i x u := by linarith only [v,p.share,t.2]
    linarith only [mul_le_mul_of_nonneg_left a r.le]
  have a : slope S i x u ≤ 4*(κ*rate S j x y) := by linarith only [t.1,p.share,w]
  linarith only [mul_le_mul_of_nonneg_left a r.le]

theorem small :
    10^10*(S.r j*angle S i j x*‖side S i x u‖) ≤ 320*(κ*length S j x y)^2 := by
  have r := S.positive_r _ p.finish.mem
  have a : 0 ≤ angle S i j x := norm_nonneg _
  linarith only [mul_le_mul_of_nonneg_left p.cost (mul_nonneg r.le a),
    mul_le_mul_of_nonneg_left p.estimate.2 (sq_nonneg κ)]

theorem late : 100*(S.r j*slope S j x u) ≤ κ*length S j x y := by
  have b := Opposite.opposite p.third p.finish.mem p.finish.left
    (show ‖S.Q i u-S.Q j x‖ ≤ κ*length S j x y/10^4 by linarith only [p.reach])
  apply le_of_mul_le_mul_left _ (mul_pos p.pos (length_pos p.finish))
  linarith only [b,p.small,sq_nonneg (κ*length S j x y)]

end Probe

end
end Voronoi.Stretch
