import Voronoi.Rungs.Turn

/-!
# Sensitivity to the relative radius along an old chord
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

theorem power (r : S.r i ≤ S.r j) :
    S.r i*angle S i j x ≤ 100000000*B^2*length S i x y := by
  linarith only [mul_le_mul_of_nonneg_left p.start.reach (zero_le_one.trans p.start.one),
    p.turn_le r]

theorem tilt_le (r : S.r i ≤ S.r j) :
    16*S.r i*angle S i j x*‖(S.L y).u-(S.L x).u‖ ≤ length S i x y := by
  linarith only [mul_le_mul_of_nonneg_right (p.power r) (norm_nonneg ((S.L y).u-(S.L x).u)),
    mul_le_mul_of_nonneg_right p.gap (length_pos p.start.hit).le,length_pos p.start.hit]

theorem turn_cost (r : S.r i ≤ S.r j) :
    1024*S.r i*angle S i j x*Flight.width S i x y ≤ (length S i x y)^2 := by
  have v : Flight.width S i x y ≤ Powers.width S i x y := by
    rw [Flight.width,Stations.projected S i]
    exact le_max_left ..
  have n : 0 ≤ Flight.width S i x y := norm_nonneg _
  have f : 10^13*B^2*Flight.width S i x y ≤ length S i x y :=
    (mul_le_mul_of_nonneg_left v (by positivity)).trans p.thin
  linarith only [mul_le_mul_of_nonneg_right (p.power r) n,
    mul_le_mul_of_nonneg_right f (length_pos p.start.hit).le,sq_nonneg (length S i x y)]

theorem scale : S.r j*rate S i x y*S.r i = S.r j*length S i x y := by
  rw [mul_assoc,mul_comm (rate S i x y),rate_mul p.start.hit]

theorem radius (r : K*S.r i ≤ S.r j) : K*length S i x y ≤ S.r j*rate S i x y := by
  linarith only [mul_le_mul_of_nonneg_right r (rate_pos p.start.hit).le,
    congrArg (K*·) (rate_mul p.start.hit)]

theorem jump (r : 64*S.r i ≤ S.r j) :
    Flight.Jump S i j x y (length S i x y) (S.r j*rate S i x y) := by
  have m : S.r i ≤ S.r j := by linarith only [r,S.positive_r _ p.start.hit.mem]
  refine ⟨p.start.hit.mem,p.finish.hit.mem,p.start.hit.left,p.finish.hit.left,p.start.hit.right,
    length_pos p.start.hit,p.scale,p.radius r,p.along,p.tilt_le m,?_⟩
  apply le_of_mul_le_mul_right _ (S.positive_r _ p.start.hit.mem)
  have f : length S i x y ≤ S.r j*rate S i x y := by
    linarith only [p.radius r,length_pos p.start.hit]
  have z := mul_le_mul_of_nonneg_left (p.turn_cost m) (S.positive_r _ p.finish.hit.mem).le
  have b := mul_le_mul_of_nonneg_right f
    (mul_pos (S.positive_r _ p.finish.hit.mem) (length_pos p.start.hit)).le
  have w := congrArg (S.r j*rate S i x y*·) p.scale
  change 1024*S.r j*angle S i j x*Flight.width S i x y*S.r i ≤ _
  linarith only [z,b,w]

end Pair

end
end Voronoi.Rungs
