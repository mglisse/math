import Voronoi.ContactOrder.Metric

/-!
# The extra factor in vertical displacements of the feet
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

theorem tilt {i : Site R3} {X : R3} {r : ℝ} (p : ‖i.normal X r-N‖ ≤ d) :
    |Height.z N i.u| ≤ d := by
  have t := abs_real_inner_le_norm (i.normal X r-N) i.u
  have n : inner ℝ (i.normal X r) i.u = 0 := by
    rw [real_inner_comm,Site.normal,real_inner_smul_right,Site.residual_orth,mul_zero]
  rw [inner_sub_left,n,zero_sub,abs_neg,i.unit,mul_one] at t
  exact t.trans p

theorem support_normal (a : i ∈ S.M) (p : x ∈ i) (j : Finset S.label) (y : S.label)
    (l : 1 ≤ S.r i) :
    inner ℝ (normal S i x) (S.Q j y-S.Q i x) ≤ ‖S.Q j y-S.Q i x‖^2/2 := by
  have e := S.ball a p j y
  rw [show S.X i-S.Q j y = S.X i-S.Q i x-(S.Q j y-S.Q i x) by abel,
      ← residual a,norm_sub_sq_real,real_inner_smul_left] at e
  apply le_of_mul_le_mul_left _ (S.positive_r _ a)
  linarith only [e,mul_le_mul_of_nonneg_right l (sq_nonneg ‖S.Q j y-S.Q i x‖)]

theorem above (a : i ∈ S.M) (p : x ∈ i) (l : 1 ≤ S.r i)
    (move : ‖S.Q j y-S.Q i x‖ ≤ s) (tilt : ‖normal S i x-N‖ ≤ t) :
    Height.z N (S.Q j y-S.Q i x) ≤ s^2/2+t*s := by
  have m := (abs_real_inner_le_norm (normal S i x-N) (S.Q j y-S.Q i x)).trans
    (mul_le_mul tilt move (norm_nonneg _) ((norm_nonneg _).trans tilt))
  rw [inner_sub_left] at m
  rw [alt]
  linarith only [support_normal a p j y l,(abs_le.mp m).1,pow_le_pow_left₀ (norm_nonneg _) move 2]

theorem altitude_gap (a : i ∈ S.M) (p : x ∈ i) (l : 1 ≤ S.r i)
    (c : j ∈ S.M) (w : y ∈ j) (r : 1 ≤ S.r j)
    (change : ‖S.Q j y-S.Q i x‖ ≤ s)
    (hi : ‖normal S i x-N‖ ≤ t) (hj : ‖normal S j y-N‖ ≤ t) :
    |Height.z N (S.Q j y-S.Q i x)| ≤ s^2/2+t*s := by
  rw [abs_le]
  refine ⟨?_,above a p l change hi⟩
  rw [norm_sub_rev] at change
  have b := above c w r change hj
  rw [← neg_sub,map_neg] at b
  linarith only [b]

theorem dual_estimate (a : i ∈ S.M) (p : x ∈ i) (l : 1 ≤ S.r i)
    (c : j ∈ S.M) (w : y ∈ j) (r : 1 ≤ S.r j) (cap : δ ≤ 8)
    (change : ‖S.Q j y-S.Q i x‖ ≤ δ*B.D)
    (hi : ‖normal S i x-B.N‖ ≤ 9*B.D) (hj : ‖normal S j y-B.N‖ ≤ 9*B.D) :
    ‖S.grad B j y-S.grad B i x‖ ≤ 26*δ := by
  have d : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans change) B.pos
  have t := altitude_gap a p l c w r change hi hj
  have b : ‖S.Q j y-S.Q i x‖ ≤ 13*δ*B.D := by
    linarith only [change,mul_nonneg d B.pos.le]
  have h : |Height.z B.N (S.Q j y-S.Q i x)-0| ≤ 13*δ*B.D^2 := by
    rw [sub_zero]
    linarith only [t,mul_le_mul_of_nonneg_right cap (mul_nonneg d (sq_nonneg B.D))]
  have m := Scale.dual_size b h
  rw [S.grad_eq,S.grad_eq,← map_sub,show 26*δ = 2*(13*δ) by ring]
  simpa only [zero_div,zero_smul,sub_zero] using m

end
end Voronoi.ContactOrder
