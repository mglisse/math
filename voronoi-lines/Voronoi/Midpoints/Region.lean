import Voronoi.Midpoints.Turn
import Voronoi.Midpoints.Vector
import Voronoi.Visits.Change

/-!
# Observations at comparable spatial scales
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
variable {f : Frame R3} {s₁ : Bool}

/-- An observation in a region of size D. Both the chord length and the
width of the whole winning set must be at least D/B. -/
structure View (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (D B : ℝ) : Prop where
  hit : S.Hit i x y
  diam : S.d i ≤ D
  wide : D ≤ B*(a i*S.d i)
  reach : D ≤ B*length S i x y

namespace View
variable (p : View S a i x y D B) (q : View S a j x y D B)
include p

theorem upper : length S i x y ≤ D :=
  (Aspect.span p.hit.mem p.hit.left p.hit.right).trans p.diam

theorem pos : 0 < D := (S.positive_d _ p.hit.mem).trans_le p.diam

theorem one : 1 ≤ B := by
  apply le_of_mul_le_mul_right _ (length_pos p.hit)
  rw [one_mul]
  exact p.upper.trans p.reach

theorem gap : Bundle.gap (S.L x).u (S.L y).u*D ≤ 4*B*Powers.width S i x y := by
  linarith only [mul_le_mul_of_nonneg_left p.reach (Bundle.gap_nonneg (S.L x).u (S.L y).u),
    mul_le_mul_of_nonneg_left (Powers.gap_length p.hit) (zero_le_one.trans p.one)]

include q
theorem turn_le (g : Stations.Caps S f) (si : Sign S a f i x s₁) (sj : Sign S a f j x s₁)
    (move : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : S.r j ≤ S.r i) :
    S.r j*angle S i j x ≤ 100000000*B*D := by
  have b := zero_lt_one.trans_le p.one
  have w := turn g p.hit.mem p.hit.left q.hit.mem q.hit.left si sj p.diam q.diam move
    ((div_le_iff₀' b).mpr p.wide) ((div_le_iff₀' b).mpr q.wide) (div_nonneg p.pos.le b.le) r
  rw [← mul_div_assoc,div_le_iff₀ b] at w
  apply le_of_mul_le_mul_right _ p.pos
  linarith only [w]

theorem width_le (move : ‖S.Q j x-S.Q i x‖ ≤ D) :
    Powers.width S j x y ≤ 13*B*Powers.width S i x y := by
  have d := p.pos
  have v : dist (S.Q j x) (S.Q i x) ≤ 3*D := by
    rw [dist_eq_norm]
    linarith only [d,move]
  have u : dist (S.Q j y) (S.Q i y) ≤ 3*D := by
    rw [dist_eq_norm]
    have s := p.upper
    have t := q.upper
    unfold length at s t
    linarith only [s,t,move,norm_sub_rev (S.Q i x) (S.Q i y),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j y) (S.Q j x) (S.Q i y),
      norm_sub_le_norm_sub_add_norm_sub (S.Q j x) (S.Q i x) (S.Q i y)]
  have l : Powers.width S j x y ≤
      Bundle.gap (S.L x).u (S.L y).u*(3*D)+Powers.width S i x y :=
    Visits.change _ _ _ _ v u
  have n : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  linarith only [p.gap,l,mul_le_mul_of_nonneg_right p.one n]

end View

end
end Voronoi.Midpoints
