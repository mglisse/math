import Voronoi.Nesting.Order

/-!
# The old contact lies on the inside of the new chord
-/

namespace Voronoi.Nesting

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

theorem signed_abs (m : 0 ≤ Travel.orient o s) : |s| = Travel.orient o s := by
  cases o
  · change 0 ≤ -s at m
    exact abs_of_nonpos (neg_nonneg.mp m)
  exact abs_of_nonneg m

/-- The travel vector points almost directly away from the new partner. -/
theorem dot (q : Pair S a j i x v y D B) (u : Predict S j x v o)
    (m : 0 ≤ Travel.orient o (Travel.step S i j x)) :
    10*inner ℝ (S.Q j x-S.Q i x) (S.Q j v-S.Q j x) ≤
      -(9*‖S.Q j x-S.Q i x‖*length S j x v) := by
  let s := Travel.step S i j x
  have b : s * along S j x v = -(|s| * |along S j x v|) := by
    rw [signed_abs m]
    exact direction u
  have a : 100*Powers.width S j x v ≤ length S j x v := by
    have d := sq_nonneg (B-1)
    have w : 0 ≤ Powers.width S j x v := (norm_nonneg _).trans (le_max_left ..)
    have g : 1 ≤ B^2 := one_le_pow₀ q.start.one
    linarith only [mul_le_mul_of_nonneg_right g w,q.thin,w]
  have z := Powers.gap_length q.start.hit
  rw [Flight.gap_small (S.L x).unit (S.L v).unit q.tilt] at z
  have h := real_inner_le_norm (s • ((S.L x).u-(S.L v).u)) (S.Q j v-S.Q j x)
  rw [real_inner_smul_left,inner_sub_left,norm_smul,Real.norm_eq_abs,← ShortPairs.length] at h
  rw [Travel.length,Travel.travel,real_inner_smul_left]
  unfold along at b
  have g := lost S j x v
  unfold along at g
  dsimp only [s] at b h
  linarith only [h,b,mul_le_mul_of_nonneg_left a (abs_nonneg (Travel.step S i j x)),
    mul_le_mul_of_nonneg_left g (abs_nonneg (Travel.step S i j x)),
    mul_le_mul_of_nonneg_left z (abs_nonneg (Travel.step S i j x)),
    mul_nonneg (abs_nonneg (Travel.step S i j x)) (length_pos q.start.hit).le]

/-- A Euclidean estimate independent of the family of lines. -/
theorem center (side : 10*inner ℝ (Y-X) (Z-Y) ≤ -(9*‖Y-X‖*‖Z-Y‖))
    (near : 100*‖Y-X‖ ≤ 51*‖Z-Y‖) :
    dist X (midpoint ℝ Y Z) + ‖Y-X‖/4 ≤ ‖Z-Y‖/2 := by
  have a := norm_nonneg (Y-X)
  have b := norm_nonneg (Z-Y)
  have c := mul_le_mul_of_nonneg_left near a
  have e : ‖(2:ℝ) • (Y-X) + (Z-Y)‖^2 ≤ (‖Z-Y‖-‖Y-X‖/2)^2 := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
      real_inner_smul_left]
    linarith only [side,c,mul_nonneg a b]
  have f : ‖(2:ℝ) • (Y-X) + (Z-Y)‖ ≤ ‖Z-Y‖-‖Y-X‖/2 :=
    le_of_sq_le_sq e (by linarith only [near,a])
  have g : (2:ℝ) • (Y-X) + (Z-Y) = (2:ℝ) • (midpoint ℝ Y Z - X) := by
    rw [midpoint_eq_smul_add,invOf_eq_inv]
    module
  rw [g,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at f
  rw [dist_comm,dist_eq_norm]
  linarith only [f]

end
end Voronoi.Nesting
