import Voronoi.Returns.Relay

/-!
# Discounting the later radius for a long station shift
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

/-- The later radius discounted by the square of the relative range.
Only the two inequalities, including an upper bound on the discount,
will be needed. -/
structure Range (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) (D R : ℝ) : Prop where
  mem : i ∈ S.M
  here : x ∈ i
  later : j ∈ S.M
  there : x ∈ j
  size : S.d i ≤ D
  shift : 10*‖S.Q j x-S.Q i x‖ ≤ D
  scaled : R*D^2 = S.r j*S.d i^2

namespace Range

variable (q : Range S i j x D R)
include q

theorem positive : 0 < R := by
  have u := S.positive_d _ q.mem
  apply pos_of_mul_pos_left (b:=D^2) _ (sq_nonneg _)
  rw [q.scaled]
  exact mul_pos (S.positive_r _ q.later) (sq_pos_of_pos u)

theorem later_bound (o : Obstacle S i W) :
    R*inner ℝ (normal S j x) ((S.L x).residual W) ≤ 3*S.d i^2 := by
  have w : 10*‖W-S.Q j x‖ ≤ 21*D := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub W (S.Q i x) (S.Q j x),
      norm_sub_rev (S.Q i x) (S.Q j x),(self_link q.mem q.here).reach o,q.shift,q.size]
  have h : S.r j*inner ℝ (normal S j x) ((S.L x).residual W) ≤ 3*D^2 := by
    rw [residual_dot S j x j W]
    linarith only [o.avoid q.later q.there,pow_le_pow_left₀ (by positivity) w 2,sq_nonneg D]
  apply le_of_mul_le_mul_left _ (S.positive_r _ q.later)
  linarith only [mul_le_mul_of_nonneg_left h q.positive.le,q.scaled]

theorem jump (v : Probe S i x x (a i*S.d i) W) (big : 1000000*S.r i ≤ R) :
    S.d i^2 ≤ 25*S.r i*(‖(S.L x).residual W‖*‖normal S i x-normal S j x‖) := by
  obtain ⟨y,l,m,d⟩ := v.arm
  let V := (S.L x).residual (S.Q i y)
  have f : S.d i^2 ≤ 20*S.r i*inner ℝ (normal S i x) V := (self_link q.mem q.here).arm l m
  have r := S.positive_r _ q.mem
  have b : 1000000*S.r i*inner ℝ (normal S j x) V ≤ 3*S.d i^2 := by
    rcases le_total 0 (inner ℝ (normal S j x) V) with t|t
    · exact (mul_le_mul_of_nonneg_right big t).trans (q.later_bound (at_contact q.mem l))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans (by positivity)
  have w := (real_inner_le_norm (normal S i x-normal S j x) V).trans
    (mul_le_mul_of_nonneg_left d (norm_nonneg _))
  rw [inner_sub_left] at w
  linarith only [f,b,mul_le_mul_of_nonneg_left w r.le,sq_nonneg (S.d i)]

theorem costs (v : Probe S i x x (a i*S.d i) W) (g : Measurements S a t)
    (big : Large (S.r i) R (t i) ‖normal S i x-normal S j x‖) :
    Costs (S.d i) (S.r i) R ‖(S.L x).residual W‖ ‖normal S i x-normal S j x‖ := by
  rcases big with h|⟨h,u⟩
  · have l := q.jump v h
    refine ⟨l,?_⟩
    linarith only [l,sq_nonneg (S.d i),mul_le_mul_of_nonneg_right h
      (mul_nonneg (norm_nonneg ((S.L x).residual W)) (norm_nonneg (normal S i x-normal S j x)))]
  have d := S.positive_d _ q.mem
  have w := mul_pos (g.pa _ q.mem) d
  have t₀ := pressure_identity g q.mem
  have l := paid d (S.positive_r _ q.mem) w (norm_nonneg _) v.wide t₀ h
  exact ⟨by linarith only [l,sq_nonneg (S.d i)], paid d q.positive w (norm_nonneg _) v.wide t₀ u⟩

end Range

end
end Voronoi.Strides
