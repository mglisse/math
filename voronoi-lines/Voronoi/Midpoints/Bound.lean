import Voronoi.Midpoints.Norm
import Voronoi.Powers.Bounds

/-!
# Motion estimated at a single end of the pair
-/

namespace Voronoi.Midpoints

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

theorem projected (e : S.Hit i x y) (f : S.Hit j x y)
    (wi : Powers.width S i x y ≤ H) :
    |inner ℝ (S.Q j y-S.Q j x) (motion S i j x y)| ≤
      S.r j*((angle S i j x+angle S i j y)*H) := by
  rw [identity e f,abs_mul,abs_of_pos (S.positive_r _ f.mem),add_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ?_ ?_)) (S.positive_r _ f.mem).le
  · exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left ((le_max_left ..).trans wi) (norm_nonneg _))
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left ((le_max_right ..).trans wi) (norm_nonneg _))

theorem along (e : S.Hit i x y) :
    S.r i*‖normal S i x-normal S i y‖ = length S i x y := by
  have v := congrArg norm (chord_vector e.mem x y)
  rwa [norm_smul,Real.norm_of_nonneg (S.positive_r _ e.mem).le] at v

theorem other (e : S.Hit i x y) (f : S.Hit j x y) (r : S.r j ≤ S.r i) :
    S.r j*angle S i j y ≤ S.r j*angle S i j x+length S i x y+length S j x y := by
  have s := S.positive_r _ f.mem
  have b : angle S i j y ≤ ‖normal S i x-normal S i y‖ + angle S i j x +
      ‖normal S j x-normal S j y‖ := by
    unfold ShortPairs.angle
    linarith only [norm_sub_le_norm_sub_add_norm_sub (normal S i y) (normal S i x) (normal S j y),
      norm_sub_rev (normal S i y) (normal S i x),
      norm_sub_le_norm_sub_add_norm_sub (normal S i x) (normal S j x) (normal S j y)]
  linarith only [mul_le_mul_of_nonneg_left b s.le,
    mul_le_mul_of_nonneg_right r (norm_nonneg (normal S i x-normal S i y)),along e,along f]

/-- At the mark with smaller radius it suffices to control the turn
at one end. The motion is twice the midpoint displacement. -/
theorem bound (e : S.Hit i x y) (f : S.Hit j x y) (r : S.r j ≤ S.r i)
    (wi : Powers.width S i x y ≤ H) (wj : Powers.width S j x y ≤ H)
    (thin : 2*H ≤ length S j x y) :
    ‖motion S i j x y‖*length S j x y ≤
      10*H*(S.r j*angle S i j x+length S i x y+length S j x y) := by
  have a : 2*‖Height.h (S.L x).u (S.Q j y-S.Q j x)‖ ≤ ‖S.Q j y-S.Q j x‖ := by
    rw [Stations.projected S j]
    have v : ‖side S j x y‖ ≤ H := (le_max_left ..).trans wj
    exact (mul_le_mul_of_nonneg_left v (by norm_num)).trans thin
  have p := projection (S.L x).unit a (motion S i j x y)
  have w : ‖side S i x y‖+‖side S j x y‖ ≤ 2*H := by
    rw [two_mul]
    exact add_le_add ((le_max_left ..).trans wi) ((le_max_left ..).trans wj)
  have z : 0 ≤ H := ((norm_nonneg _).trans (le_max_left ..)).trans wi
  rw [← length] at p
  linarith only [p,projected e f wi,mul_le_mul_of_nonneg_right (other e f r) z,
    mul_le_mul_of_nonneg_right ((transverse S i j x y).trans w) (length_pos f).le,
    mul_nonneg z (length_pos e).le,mul_nonneg z (mul_nonneg (S.positive_r _ f.mem).le
      (show 0 ≤ angle S i j x from norm_nonneg _))]

end
end Voronoi.Midpoints
