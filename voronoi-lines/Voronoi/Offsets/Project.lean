import Voronoi.Widths.Projection
import Voronoi.Echoes.Pair
import Voronoi.Flight.Advance
import Voronoi.ShortPairs.Rate

/-!
# Reading the short chord from a displacement along one of its lines
-/

namespace Voronoi.Offsets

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

theorem tilt (small : Chords.slope S x y ≤ 1/2) :
    1/2 ≤ |inner ℝ (S.L y).u (S.L x).u| := by
  have b := abs_real_inner_le_norm ((S.L y).u-(S.L x).u) (S.L x).u
  rw [inner_sub_left,real_inner_self_eq_norm_sq,(S.L x).unit] at b
  unfold Chords.slope at small
  linarith only [(abs_le.mp b).1,small,le_abs_self (inner ℝ (S.L y).u (S.L x).u)]

theorem change (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    |inner ℝ (normal S i x) (offset S j x y) - inner ℝ (normal S i x) (offset S i x y)| =
      ‖S.Q j x-S.Q i x‖ * |inner ℝ (S.L y).u (S.L x).u| * slope S i x y := by
  rw [← inner_sub_right,offset,offset,sub_sub_sub_comm,inner_sub_right]
  have zero : inner ℝ (normal S i x) (S.Q j x-S.Q i x) = 0 := by
    rw [Travel.travel,inner_smul_right,real_inner_comm,normal_orth,mul_zero]
  rw [zero,sub_zero,Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,
    ← sub_smul,inner_smul_right,abs_mul,real_inner_comm,Site.station,Site.station,
    ← inner_sub_right,Travel.length,Travel.travel,inner_smul_right,abs_mul]
  rfl

theorem across (f : S.Hit i x y) (axial : 10*size S i x y ≤ length S i x y)
    (small : Chords.slope S x y ≤ 1/2) (j : Finset S.label) :
    ‖S.Q j x-S.Q i x‖*rate S i x y ≤
        4*(|inner ℝ (normal S i x) (offset S j x y)| +
           |inner ℝ (normal S i x) (offset S i x y)|) := by
  have b := abs_sub (inner ℝ (normal S i x) (offset S j x y))
    (inner ℝ (normal S i x) (offset S i x y))
  rw [change] at b
  have p := mul_le_mul_of_nonneg_left (rate_control f axial).2 (norm_nonneg (S.Q j x-S.Q i x))
  have s : 0 ≤ slope S i x y := abs_nonneg _
  linarith only [b,p,mul_le_mul_of_nonneg_right (tilt small)
    (mul_nonneg (norm_nonneg (S.Q j x-S.Q i x)) s)]

theorem at_own (f : S.Hit i x y) :
    |inner ℝ (normal S i x) (offset S i x y)| ≤ length S i x y * rate S i x y := by
  apply le_of_mul_le_mul_left _ (S.positive_r _ f.mem)
  rw [mul_left_comm _ (length S i x y),rate_mul f,← pow_two]
  exact Widths.own f

theorem compare (f : S.Hit i x y) (g : S.Hit j x y)
    (axial : 10*size S i x y ≤ length S i x y)
    (small : Chords.slope S x y ≤ 1/2) :
    ‖S.Q j x-S.Q i x‖ * rate S i x y ≤
       4*(length S i x y * rate S i x y + length S j x y * rate S j x y +
          size S j x y * angle S i j x) := by
  have v := abs_real_inner_le_norm (normal S i x-normal S j x) (offset S j x y)
  rw [inner_sub_left,norm_offset,mul_comm] at v
  have b := (abs_sub_abs_le_abs_sub _ _).trans v
  change _ ≤ size S j x y * angle S i j x at b
  linarith only [b,across f axial small j,at_own f,at_own g]

theorem two (f : S.Hit i x y) (g : S.Hit j x y)
    (small : Chords.slope S x y ≤ 1/2) (cap : angle S i j x ≤ 1) :
    Chords.slope S x y * angle S i j x ≤ 16*(rate S i x y+rate S j x y) :=
  (Opposite.axes f g.mem g.left (by linarith only [small]) cap).trans
    (mul_le_mul_of_nonneg_left (add_le_add (Opposite.slope_rate f)
      (Opposite.slope_rate g)) (by norm_num))

end
end Voronoi.Offsets
