import Voronoi.Offsets.Project
import Voronoi.Widths.Turn

/-!
# A bound for the normal error without comparing radii
-/

namespace Voronoi.Zoom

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

/-- The second chord must be nearly longitudinal. No size relation
between the radii, nor between the two lengths, is required. -/
theorem rates (f : S.Hit i x y) (g : S.Hit j x y)
    (axial : 10*size S j x y ≤ length S j x y) :
    rate S j x y ≤ 2*(rate S i x y+Chords.slope S x y * angle S i j x) := by
  have b := gap_slope S j i x y
  rw [ShortPairs.angle,norm_sub_rev (normal S j x), norm_sub_rev (S.L x).u] at b
  change slope S j x y ≤ slope S i x y+Chords.slope S x y*angle S i j x at b
  linarith only [b,(rate_control g axial).2,Opposite.slope_rate f]

theorem project (f : S.Hit i x y) (g : S.Hit j x y)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (p : 0 < size S i x y) :
    size S i x y * angle S i j x ≤ 8*(length S i x y * rate S i x y +
        (length S j x y + ‖S.Q j x-S.Q i x‖)*rate S j x y) := by
  have b := Bundle.bearing p (S.L x).unit (norm_offset S i x y).symm.le
    (Widths.perpendicular i cap) (norm_normal f.mem f.left) (norm_normal g.mem g.left) small
  rw [normal_orth,normal_orth,abs_zero,add_zero,mul_zero,zero_add,← ShortPairs.angle,
    real_inner_comm _ (offset S i x y),real_inner_comm _ (offset S i x y)] at b
  have u := abs_sub_abs_le_abs_sub (inner ℝ (normal S j x) (offset S i x y))
    (inner ℝ (normal S j x) (offset S j x y))
  have h := mul_le_mul_of_nonneg_left (Opposite.slope_rate g) (norm_nonneg (S.Q j x-S.Q i x))
  linarith only [b,u.trans (Widths.travel S j i x y),Offsets.at_own f,Offsets.at_own g,h]

/-- View the station and both lengths at a scale below transverse
offset divided by direction gap. Only the first radius enters. -/
theorem turn (f : S.Hit i x y) (g : S.Hit j x y)
    (axial : 10*size S j x y ≤ length S j x y)
    (cap : Chords.slope S x y ≤ 1/2) (small : angle S i j x ≤ 1)
    (p : 0 < size S i x y)
    (stable : 32*Chords.slope S x y*(length S j x y + ‖S.Q j x-S.Q i x‖) ≤ size S i x y) :
    size S i x y * (S.r i*angle S i j x) ≤ 32*length S i x y *
        (length S i x y+length S j x y+‖S.Q j x-S.Q i x‖) := by
  have h : 0 ≤ angle S i j x := norm_nonneg _
  have s := mul_le_mul_of_nonneg_right stable h
  have z := mul_le_mul_of_nonneg_left (rates f g axial)
    (add_nonneg (length_pos g).le (norm_nonneg (S.Q j x-S.Q i x)))
  have a : size S i x y * angle S i j x ≤ 32*rate S i x y *
      (length S i x y+length S j x y+‖S.Q j x-S.Q i x‖) := by
    linarith only [project f g cap small p,s,z,mul_pos (length_pos f) (rate_pos f)]
  have w := mul_le_mul_of_nonneg_left a (S.positive_r _ f.mem).le
  rw [mul_left_comm,← mul_assoc (S.r i) (32*_), mul_left_comm (S.r i) 32, rate_mul f] at w
  exact w

end
end Voronoi.Zoom
