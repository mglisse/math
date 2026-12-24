import Voronoi.Nesting.Test

/-!
# Controlling the errors in a region of bounded size and resolution
-/

namespace Voronoi.Nesting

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
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

/-- Both the slipping term and the test for the turn have length at most
a constant times B times the width of the tested chord. -/
theorem slip_cost (p : Pair S a i j x y v D B) :
    ‖slip S i j x y‖ ≤ 5*B*Powers.width S i x y := by
  have b := p.start.one
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  have f : |Travel.step S i j x| ≤ D := by
    rw [← Travel.length]
    linarith only [p.move,p.start.pos]
  have z := p.start.gap
  rw [Flight.gap_small (S.L x).unit (S.L y).unit p.tilt,norm_sub_rev] at z
  linarith only [slip_le S i j x y,mul_le_mul_of_nonneg_right f
    (norm_nonneg ((S.L y).u-(S.L x).u)),z,mul_le_mul_of_nonneg_right b w]

theorem test_cost (p : Pair S a i j x y v D B) (q : 0 < ρ₀) (h : ρ₀ ≤ 64*B) :
    ‖slip S i j x y‖ + ρ₀*|along S i x y| * ‖(S.L y).u-(S.L x).u‖ ≤
      300*B*Powers.width S i x y := by
  have b := zero_lt_one.trans_le p.start.one
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  have z := Powers.gap_length p.start.hit
  rw [Flight.gap_small (S.L x).unit (S.L y).unit p.tilt,norm_sub_rev] at z
  have g : |along S i x y| * ‖(S.L y).u-(S.L x).u‖ ≤ 4*Powers.width S i x y := by
    linarith only [mul_le_mul_of_nonneg_right (short S i x y)
      (norm_nonneg ((S.L y).u-(S.L x).u)),z]
  linarith only [slip_cost p,mul_le_mul_of_nonneg_left g q.le,mul_le_mul_of_nonneg_right h w,
    mul_nonneg b.le w]

theorem change (p : Pair S a i j x y v D B) (h : S.r i ≤ 64*B*S.r j) :
    S.r i*angle S i j x ≤ 10^10*B^3*length S i x y := by
  have b := p.start.one
  have d := length_pos p.start.hit
  rcases le_total (S.r i) (S.r j) with l|l
  · have u := p.power l
    have e : B^2 ≤ B^3 := pow_le_pow_right₀ b (by decide)
    linarith only [u,mul_le_mul_of_nonneg_right e d.le,
      mul_nonneg (sq_nonneg B) d.le]
  obtain ⟨f,s,g,u,w⟩ := p.sign
  have t := zero_lt_one.trans_le b
  have z := turn g p.start.hit.mem p.start.hit.left p.finish.hit.mem p.finish.hit.left u w
    p.start.diam p.finish.diam p.move ((div_le_iff₀' t).mpr p.start.wide)
      ((div_le_iff₀' t).mpr p.finish.wide) (div_nonneg p.start.pos.le t.le) l
  rw [← mul_div_assoc,div_le_iff₀ t] at z
  have k : S.r j*angle S i j x ≤ 10^8*B*D := by
    apply le_of_mul_le_mul_right _ p.start.pos
    linarith only [z]
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ angle S i j x from norm_nonneg _),mul_le_mul_of_nonneg_left k t.le,
    mul_le_mul_of_nonneg_left p.start.reach (sq_nonneg B),
    mul_nonneg (sq_nonneg B) p.start.pos.le]

theorem range_high (p : Pair S a i j x y v D B) :
    S.r j/S.r i ≤ 64*B := (div_le_iff₀ (S.positive_r _ p.start.hit.mem)).mpr p.bound

theorem range_low (p : Pair S a i j x y v D B) (h : S.r i ≤ 64*B*S.r j) :
    1 ≤ 64*B*(S.r j/S.r i) := by
  rw [← mul_div_assoc,le_div_iff₀ (S.positive_r _ p.start.hit.mem),one_mul]
  exact h

end
end Voronoi.Nesting
