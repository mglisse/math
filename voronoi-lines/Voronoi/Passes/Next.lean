import Voronoi.Passes.Third

/-!
# Using a later visit to bound displacement on the first two
-/

namespace Voronoi.Passes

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

/-- Consequence of excluding a return in the same band. Only H at
the smaller radius and the room at that radius enter this step. -/
theorem later (g : Measurements S a t) (p : Ready S a t i x y A)
    (q : Ready S a t k x y C) (gap : Chords.slope S x y ≤ 1/2)
    (low : D ≤ A) (high : D ≤ C)
    (admit : 1000*S.r i ≤ S.r k ∨ 1000*S.r k ≤ S.r i ∨
      S.r k ≤ 2*S.r i ∧ D ≤ S.r k*angle S i k x) :
    D ≤ 100000*S.r i*angle S i k x := by
  have n : 0 ≤ angle S i k x := norm_nonneg _
  rcases admit with h|h|⟨h,j⟩
  · exact low.trans (raised g p q gap h).le
  · have u := raised g q p gap h
    rw [ShortPairs.angle,norm_sub_rev,← ShortPairs.angle] at u
    linarith only [high,u,mul_le_mul_of_nonneg_right h n,
      mul_nonneg (S.positive_r _ q.hit.mem).le n]
  linarith only [j,mul_le_mul_of_nonneg_right h n,mul_nonneg (S.positive_r _ p.hit.mem).le n]

/-- At three disjoint paths the second either makes a large turn
from the first or has small motion at both short ends. -/
theorem advance (g : Measurements S a t) (p : Ready S a t i x y A)
    (q : Ready S a t k x y C) (f : Interior.Seen S i j x y)
    (h : Zoom.Fits S j x y O s) (k₀ : Zoom.Fits S k x y O s)
    (cap : angle S j k x ≤ 1) (room : S.d j ≤ s)
    (tiny : 10^6*(length S i x y+length S j x y) ≤ S.d j)
    (turn : S.r i*angle S i j x ≤ B)
    (small : 10^7*Chords.slope S x y*s*B ≤ S.d j*length S i x y)
    (allow : 10^12*s*B ≤ S.d j*D) (pos : 0 < D)
    (low : D ≤ A) (high : D ≤ C)
    (admit : 1000*S.r i ≤ S.r k ∨ 1000*S.r k ≤ S.r i ∨
      S.r k ≤ 2*S.r i ∧ D ≤ S.r k*angle S i k x) :
    10*‖S.Q j x-S.Q i x‖ ≤ S.d j ∧ 10*‖S.Q j y-S.Q i y‖ ≤ S.d j := by
  have d₀ := S.positive_d _ f.sight.mem
  have move : 100*‖S.Q j x-S.Q i x‖ ≤ S.d j := by
    by_contra! w
    have l := later g p q f.narrow low high admit
    have v := third f h k₀ q.width cap room tiny w.le turn small
    linarith only [v,mul_le_mul_of_nonneg_left l d₀.le,allow,mul_pos d₀ pos]
  have z : ‖S.Q j y-S.Q i y‖ ≤ length S j x y+‖S.Q j x-S.Q i x‖+length S i x y := by
    unfold length
    linarith only [norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q j x) (S.Q i y),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j x) (S.Q i x) (S.Q i y),
      norm_sub_rev (S.Q i x) (S.Q i y)]
  constructor <;> linarith only [z,move,tiny,d₀]

end
end Voronoi.Passes
