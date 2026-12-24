import Voronoi.Stretch.Visit

/-!
# What a large decrease in relative width implies on a repeated pair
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
open Powers

/-- Only the displacement at x is tested. -/
structure Fall (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i j : Finset S.label) (x y : S.label) (κ : ℝ) : Prop where
  left : Visit S a t i x y
  right : Visit S a t j x y
  close : ‖S.Q i x-S.Q j x‖ ≤ 10^28*t i
  part : κ ≤ 1
  drop : 10^46*a j ≤ κ*a i^2

namespace Fall
variable (p : Fall S a t i j x y κ)
include p

theorem positive : 0 < κ :=
  pos_of_mul_pos_left ((mul_pos (by norm_num) p.right.pa).trans_le p.drop) (sq_nonneg _)

theorem strict : 10^46*a j ≤ a i :=
  p.drop.trans ((mul_le_of_le_one_left (sq_nonneg _) p.part).trans
    (by rw [sq]; exact mul_le_of_le_one_right p.left.pa.le (by linarith only [p.left.small])))

theorem far : 10^40*t i ≤ κ*length S j x y := by
  have b := p.left.compare p.right p.close
  rw [p.left.eq] at b
  apply le_of_mul_le_mul_left _ p.right.pa
  linarith only [mul_le_mul_of_nonneg_left b p.positive.le,
    mul_le_mul_of_nonneg_right p.drop p.left.pt.le,
    mul_le_mul_of_nonneg_right p.part (mul_pos p.right.pa p.left.pt).le,
    mul_pos p.right.pa p.left.pt]

theorem large : 10^40*length S i x y ≤ length S j x y :=
  (mul_le_mul_of_nonneg_left (p.left.bound.trans p.left.scale) (by norm_num)).trans
    (p.far.trans (mul_le_of_le_one_left (length_pos p.right.hit).le p.part))

theorem reach (z : S.label) (m : z ∈ i) :
    10^4*‖S.Q i z-S.Q j x‖ ≤ κ*length S j x y := by
  linarith only [p.far,p.close,p.left.scale,p.left.pt,
    norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (S.Q i x) (S.Q j x),
    Aspect.span p.left.hit.mem p.left.hit.left m]

theorem front : a i*S.d i ≤ 36*‖side S i x y‖ :=
  p.left.forward (by linarith only [p.strict,p.right.tilt,p.right.pa])

/-- The extra observation supplies this much smaller direction gap.
The distance from the earlier contact on y to x can then change by
only a small fraction even over the full new chord. -/
theorem move (low : 10^10*Chords.slope S x y ≤ a j) (cap : angle S i j x ≤ 1) :
    Move S i j x y := by
  have u := p.reach y p.left.hit.right
  have v := length_pos p.right.hit
  have r := mul_le_of_le_one_left v.le p.part
  refine ⟨p.left.hit,p.right.hit,cap,by linarith only [p.large,length_pos p.left.hit],
    by linarith only [u,r,v],?_,p.left.narrow,p.right.narrow⟩
  have e := p.right.forward (by linarith only [low,p.right.pa])
  have g : ‖S.Q j y-S.Q i y‖ ≤ 2*length S j x y := by
    have d := norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q j x) (S.Q i y)
    rw [norm_sub_rev (S.Q j x) (S.Q i y),← length] at d
    linarith only [d,u,r,v]
  have f : ‖side S j x y‖ ≤ Chords.slope S x y*(2*length S j x y)+‖side S i x y‖ :=
    (Visits.shift (S.L x) (S.L y) (S.X j) (S.X i)).trans
      (add_le_add (mul_le_mul (Bundle.gap_le.trans (by rw [norm_sub_rev]; exact le_rfl))
        (by rwa [dist_eq_norm]) dist_nonneg (Chords.slope_nonneg S x y)) le_rfl)
  linarith only [f,e,mul_le_mul_of_nonneg_right low v.le,
    mul_le_mul_of_nonneg_left p.right.bound p.right.pa.le,mul_pos p.right.pa v]

end Fall

end
end Voronoi.Stretch
