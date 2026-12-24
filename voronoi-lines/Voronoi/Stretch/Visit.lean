import Voronoi.Stretch.Length
import Voronoi.Powers.Links

/-!
# A long pair as seen from one of its contacts
-/

namespace Voronoi.Stretch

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
open Powers

/-- Record one end of a long chord. The allowed displacement is a
large fixed multiple of the pressure length at the first mark. -/
structure Visit (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) : Prop where
  hit : S.Hit i x y
  long : S.d i ≤ 2*length S i x y
  wide : a i*S.d i ≤ 18*width S i x y
  upper : width S i x y ≤ a i*S.d i
  small : 100*a i ≤ 1
  pa : 0 < a i
  pt : 0 < t i
  eq : S.d i = t i*a i
  tilt : Chords.slope S x y ≤ 8*a i

theorem reverse_side (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    ‖side S i y x‖ ≤ ‖side S i x y‖ + Chords.slope S x y*length S i x y := by
  have h := Bundle.projection (S.L y).unit (S.L x).unit (S.Q i y-S.Q i x)
  rw [Stations.projected S i x,show S.Q i y-S.Q i x = -(S.Q i x-S.Q i y) by abel,
    map_neg,norm_neg,Stations.projected S i y,norm_neg,norm_sub_rev (S.Q i x)] at h
  exact h

namespace Visit
variable (p : Visit S a t i x y) (q : Visit S a t j x y)
include p

theorem bound : length S i x y ≤ S.d i := Aspect.span p.hit.mem p.hit.left p.hit.right

theorem pd : 0 < S.d i := S.positive_d _ p.hit.mem

theorem scale : S.d i ≤ t i := by
  rw [p.eq]
  exact mul_le_of_le_one_right p.pt.le (by linarith only [p.small])

theorem narrow : 10*‖side S i y x‖ ≤ length S i x y := by
  have h : ‖side S i y x‖ ≤ a i*S.d i := (le_max_right ..).trans p.upper
  linarith only [h,p.long,mul_le_mul_of_nonneg_right p.small p.pd.le,p.pd]

theorem forward (h : 100*Chords.slope S x y ≤ a i) :
    a i*S.d i ≤ 36*‖side S i x y‖ := by
  have e : width S i x y ≤ ‖side S i x y‖ + Chords.slope S x y*length S i x y :=
    max_le (le_add_of_nonneg_right
      (mul_nonneg (Chords.slope_nonneg S x y) (length_pos p.hit).le))
      (reverse_side S i x y)
  linarith only [e,p.wide,mul_le_mul_of_nonneg_right h p.pd.le,
    mul_le_mul_of_nonneg_left p.bound (Chords.slope_nonneg S x y),mul_pos p.pa p.pd]

include q

theorem compare (s : ‖S.Q i x-S.Q j x‖ ≤ 10^28*t i) :
    a i*S.d i ≤ 10^32*a j*t i + 400*a j*length S j x y := by
  have e : ‖S.Q i y-S.Q j y‖ ≤ 10^29*t i+length S j x y := by
    have d : ‖S.Q i y-S.Q j x‖ ≤ length S i x y + ‖S.Q i x-S.Q j x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have b : ‖S.Q i y-S.Q j y‖ ≤ ‖S.Q i y-S.Q j x‖+length S j x y := by
      unfold length
      rw [norm_sub_rev (S.Q j y) (S.Q j x)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith only [b,d,s,p.bound,p.scale,p.pt]
  have g : Bundle.gap (S.L x).u (S.L y).u ≤ 8*a j := by
    refine Bundle.gap_le.trans ?_
    rw [norm_sub_rev]
    exact q.tilt
  let d := 10^29*t i+length S j x y
  have u : 0 < d := add_pos (mul_pos (by norm_num) p.pt) (length_pos q.hit)
  have f : width S i x y ≤ Bundle.gap (S.L x).u (S.L y).u*d + width S j x y :=
    Visits.change _ _ _ _ (by rw [dist_eq_norm]; exact s.trans (by
      unfold d; linarith only [p.pt,length_pos q.hit])) (by rw [dist_eq_norm]; exact e)
  have z := mul_le_mul_of_nonneg_right g u.le
  unfold d at z f
  linarith only [z,f,p.wide,q.upper,mul_le_mul_of_nonneg_left q.long q.pa.le,
    mul_pos q.pa p.pt,mul_pos q.pa (length_pos q.hit)]

end Visit

end
end Voronoi.Stretch
