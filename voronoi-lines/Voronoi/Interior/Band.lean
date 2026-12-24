import Voronoi.Interior.Shift

/-!
# The order of the radii at a small turn
-/

namespace Voronoi.Interior

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value angle
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open ShortPairs Soft

/-- The extra small parameters for replacing the angular error by a
station error. This uses just one of the two diameter to width ratios. -/
structure Clear (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) : Prop
    extends Seen S i j x y where
  short : 10^8*length S i x y ≤ S.d i
  cost : 10^8*size S i x y*(S.r i*angle S i j x) ≤ S.d i*length S i x y

namespace Clear

variable (f : Clear S i j x y)
include f

theorem travel :
    10^6*‖S.Q j x-S.Q i x‖ ≤ S.d i + 16000000*length S j x y := by
  apply le_of_mul_le_mul_right _ (length_pos f.anchor)
  linarith only [f.move,f.cost,mul_le_mul_of_nonneg_right f.short (length_pos f.anchor).le,
    mul_pos (S.positive_d _ f.anchor.mem) (length_pos f.anchor)]

theorem order (g : Measurements S a t) (thin : 100*a i ≤ 1)
    (same : ∀ z ∈ i, ‖(S.L z).u-(S.L x).u‖ ≤ 1/2)
    (turn : 100000*S.r i*angle S i j x ≤ t i) :
    S.r j < 1000*S.r i := by
  by_contra! h
  have v := Offsets.fly g f.anchor.mem f.anchor.left f.sight.mem f.sight.left thin same h turn
  have p := S.positive_d _ f.anchor.mem
  have q := S.positive_r _ f.anchor.mem
  have u := S.positive_r _ f.sight.mem
  linarith only [v,mul_le_mul_of_nonneg_left f.travel q.le,f.length_ratio,
     mul_le_mul_of_nonneg_right h p.le,mul_le_mul_of_nonneg_left f.short u.le,mul_pos q p]

theorem close (q : S.r j ≤ 2*S.r i) :
    10000*‖S.Q j x-S.Q i x‖ ≤ S.d i ∧ 10000*‖S.Q j y-S.Q i y‖ ≤ S.d i := by
  have l : length S j x y ≤ 6*length S i x y := by
    apply le_of_mul_le_mul_left _ (S.positive_r _ f.anchor.mem)
    linarith only [f.length_ratio,mul_le_mul_of_nonneg_right q (length_pos f.anchor).le]
  have z : ‖S.Q j y-S.Q i y‖ ≤ length S j x y+‖S.Q j x-S.Q i x‖+length S i x y := by
    unfold length
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q j x) (S.Q i y),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j x) (S.Q i x) (S.Q i y),
      norm_sub_rev (S.Q i x) (S.Q i y)]
  constructor <;> linarith only [z,l,f.travel,f.short,length_pos f.anchor]

end Clear

end
end Voronoi.Interior
