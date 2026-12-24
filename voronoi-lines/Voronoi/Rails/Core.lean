import Voronoi.Rails.Long
import Voronoi.Rails.Across

/-!
# Localizing repeated observations on a short pair
-/

namespace Voronoi.Rails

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
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ℝ} {Y₀ Y₁ : R3}
open Powers

namespace Seen
variable (p : Seen S a t i x y A O ρ) (q : Seen S a t j x y B O ρ)
include p q

theorem upper (s : Same S a i j x) (r : S.r i ≤ S.r j) :
    (S.r i/S.r j)*length S j x y ≤ 2*length S i x y := by
  have t : 2*‖deviation S j i x y‖ ≤ length S i x y := by
    linarith only [p.follows q s r,norm_nonneg (motion S j i x y)]
  have l := norm_sub_norm_le ((S.r i/S.r j) • (S.Q j y-S.Q j x)) (S.Q i y-S.Q i x)
  rw [deviation,ratio_vector q.hit] at t
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg p.pr.le q.pr.le)] at l
  unfold length at *
  linarith only [l,t,norm_nonneg (S.Q i y-S.Q i x)]

theorem rate (s : Same S a i j x) :
    S.r i*length S j x y ≤ 2*length S i x y*S.r j := by
  rcases le_total (S.r i) (S.r j) with r|r
  · have g := p.upper q s r
    rwa [div_mul_eq_mul_div,div_le_iff₀ q.pr] at g
  have g := q.compare p s.symm r
  rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ p.pr] at g
  linarith only [g]

theorem near_length (s : Same S a i j x) (r : S.r j ≤ K*S.r i) :
    length S j x y ≤ 2*K*length S i x y := by
  apply le_of_mul_le_mul_left _ p.pr
  linarith only [p.rate q s,mul_le_mul_of_nonneg_left r p.pl.le]

theorem station (s : Same S a i j x) :
    2*‖S.Q j x-S.Q i x‖ ≤ 2*length S i x y + 2*length S j x y := by
  have d : ‖motion S j i x y‖ ≤ length S i x y + length S j x y := by
    rcases le_total (S.r i) (S.r j) with r|r
    · linarith only [p.follows q s r,p.pl,q.pl,norm_nonneg (deviation S j i x y)]
    have l := q.follows p s.symm r
    rw [motion,norm_sub_rev (S.Q j x+S.Q j y)] at l
    unfold motion
    linarith only [l,p.pl,q.pl,norm_nonneg (deviation S i j x y)]
  have e : (2:ℝ) • (S.Q i x-S.Q j x) =
      motion S j i x y + ((S.Q j y-S.Q j x)-(S.Q i y-S.Q i x)) := by
    unfold motion; module
  have l := norm_add_le (motion S j i x y) ((S.Q j y-S.Q j x)-(S.Q i y-S.Q i x))
  rw [← e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_sub_rev (S.Q i x)] at l
  unfold length at *
  linarith only [l,d,norm_sub_le (S.Q j y-S.Q j x) (S.Q i y-S.Q i x)]

theorem near_position (s : Same S a i j x) (k : 1 ≤ K) (r : S.r j ≤ K*S.r i) :
    ‖S.Q j x-S.Q i x‖ ≤ 3*K*length S i x y := by
  linarith only [p.station q s,p.near_length q s r, mul_le_mul_of_nonneg_right k p.pl.le]

end Seen

end
end Voronoi.Rails
