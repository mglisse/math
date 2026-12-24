import Voronoi.Rungs.Pulse
import Voronoi.Travel.Stride

/-!
# The direction of travel and a limit on the next radius
-/

namespace Voronoi.Rungs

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

namespace Pair
variable (p : Pair S a i j x y v D B)
include p

theorem small : 10^12*B*‖(S.L y).u-(S.L x).u‖ ≤ 1 := by
  have v : B ≤ B^2 := by nlinarith only [p.start.one]
  linarith only [p.gap,mul_le_mul_of_nonneg_right v (norm_nonneg ((S.L y).u-(S.L x).u))]

theorem bound : S.r j ≤ 64*B*S.r i := by
  have b := p.start.one
  have d := length_pos p.start.hit
  have r := S.positive_r _ p.start.hit.mem
  rcases le_total (S.r j) (64*S.r i) with h|h
  · linarith only [h,mul_le_mul_of_nonneg_right b r.le]
  have z : ‖(S.L y).u-(S.L x).u‖ ≤ 1/2 := by
    linarith only [p.small,mul_le_mul_of_nonneg_right b (norm_nonneg ((S.L y).u-(S.L x).u))]
  have e : S.r j*rate S i x y ≤ 64*B*length S i x y := by
    linarith only [(p.jump h).distance z,p.move,p.start.reach,p.start.pos]
  apply le_of_mul_le_mul_right _ d
  linarith only [p.scale,mul_le_mul_of_nonneg_right e r.le]

theorem run (rise : 10^8*S.r i ≤ S.r j)
    (sign : Travel.orient o (inner ℝ (S.L y).u (S.Q i y-S.Q i x)) ≤ 0) :
    Travel.Advance S i j x o (length S i x y) := by
  have h : 64*S.r i ≤ S.r j := by linarith only [rise,S.positive_r _ p.start.hit.mem]
  have w : 64*‖(S.L y).u-(S.L x).u‖^2 * |Travel.step S i j x| ≤ S.r j*rate S i x y := by
    rw [← Travel.length]
    have b := p.tilt
    rw [norm_sub_rev] at b
    have l := norm_nonneg ((S.L y).u-(S.L x).u)
    have z := norm_nonneg (S.Q j x-S.Q i x)
    have f : ‖(S.L y).u-(S.L x).u‖^2 ≤ ‖(S.L y).u-(S.L x).u‖ := by
      rw [sq]
      exact mul_le_of_le_one_left l b
    have a : ‖S.Q j x-S.Q i x‖ ≤ B*length S i x y := by linarith only [z,p.move,p.start.reach]
    linarith only [mul_le_mul_of_nonneg_right f z,mul_le_mul_of_nonneg_left a l,
      mul_le_mul_of_nonneg_right p.small (length_pos p.start.hit).le,
      p.radius h,length_pos p.start.hit]
  exact ⟨p.start.hit.mem,p.finish.hit.mem,p.start.hit.left,p.finish.hit.left,
    by linarith only [p.radius rise,(p.jump h).signed sign w,length_pos p.start.hit]⟩

end Pair

end
end Voronoi.Rungs
