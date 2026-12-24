import Voronoi.Midpoints.Region
import Voronoi.Flight.Condition
import Voronoi.Flight.Linear

/-!
# Travel when the two observations share just one line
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

/-- The later endpoints may come from different chords. The old
chord controls the comparison. -/
structure Pair (S : Sample R3 χ) (a : Finset S.label → ℝ) (i j : Finset S.label)
    (x y v : S.label) (D B : ℝ) : Prop where
  start : View S a i x y D B
  finish : View S a j x v D B
  move : 10*‖S.Q j x-S.Q i x‖ ≤ D
  sign : ∃ f s, Stations.Caps S f ∧ Sign S a f i x s ∧ Sign S a f j x s
  tilt : ‖(S.L x).u-(S.L y).u‖ ≤ 1
  thin : 10^13*B^2*Powers.width S i x y ≤ length S i x y

namespace Pair
variable (p : Pair S a i j x y v D B)
include p

theorem turn_le (r : S.r i ≤ S.r j) :
    S.r i*angle S i j x ≤ 100000000*B*D := by
  obtain ⟨f,s,g,u,w⟩ := p.sign
  have b := zero_lt_one.trans_le p.start.one
  have m := p.move
  rw [norm_sub_rev] at m
  have h := turn g p.finish.hit.mem p.finish.hit.left p.start.hit.mem p.start.hit.left w u
    p.finish.diam p.start.diam m ((div_le_iff₀' b).mpr p.finish.wide)
      ((div_le_iff₀' b).mpr p.start.wide) (div_nonneg p.start.pos.le b.le) r
  rw [← mul_div_assoc,div_le_iff₀ b,show angle S j i x = angle S i j x from norm_sub_rev ..] at h
  apply le_of_mul_le_mul_right _ p.start.pos
  linarith only [h]

theorem width : 10*Powers.width S i x y ≤ length S i x y := by
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  linarith only [w,p.thin,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) p.start.one) w]

theorem along :
    length S i x y ≤ 3*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)| := by
  have e := span (S.L y).unit (S.Q i x-S.Q i y)
  rw [Stations.projected S i,norm_sub_rev,← neg_sub (S.Q i y),inner_neg_right,abs_neg] at e
  have w : ‖side S i y x‖ ≤ Powers.width S i x y := le_max_right ..
  linarith! only [e,w,p.width,length_pos p.start.hit]

theorem gap : 10^12*B^2*‖(S.L y).u-(S.L x).u‖ ≤ 1 := by
  have w := Powers.gap_length p.start.hit
  rw [Flight.gap_small (S.L x).unit (S.L y).unit p.tilt,norm_sub_rev] at w
  apply le_of_mul_le_mul_right _ (length_pos p.start.hit)
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg B),p.thin,length_pos p.start.hit]

end Pair

end
end Voronoi.Rungs
