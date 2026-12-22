import Voronoi.Breadth.Data

/-!
# Empty-sphere comparison in the normal coordinates of a winning line
-/

namespace Voronoi.Breadth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}

/-- The extra square is the improvement from projecting onto the whole
line y rather than testing only its contact at j. -/
theorem improved (mi : i ∈ S.M) (mx : x ∈ i) (j : Finset S.label) (y : S.label) :
    2*S.r i*inner ℝ (normal S i x) (S.Q j y-S.Q i x) +
      (inner ℝ (S.L y).u (S.X i-S.Q j y))^2 ≤ ‖S.Q j y-S.Q i x‖^2 := by
  have cmp : ‖S.X i-S.Q i x‖^2 + (inner ℝ (S.L y).u (S.X i-S.Q j y))^2 ≤
      ‖S.X i-S.Q j y‖^2 := by
    change ‖(S.L x).residual (S.X i)‖^2 +
      ((S.L y).station (S.X i-S.Q j y))^2 ≤
      ‖S.X i-(S.L y).atStation ((S.L y).station (S.X j))‖^2
    have e : (S.L y).station (S.X i-S.Q j y) =
        (S.L y).station (S.X i)-(S.L y).station (S.X j) := by
      have t : (S.L y).station (S.Q j y) = (S.L y).station (S.X j) :=
        (S.L y).station_at _
      rw [← t]
      exact inner_sub_right _ _ _
    rw [Site.distance,Site.distance_decomposition,e]
    have h : (S.L y).score (S.X i) ≤ (S.L x).score (S.X i) :=
      (S.s.mark _ mi).wins.win mx y
    linarith only [h]
  have e := norm_sub_sq_real (S.X i-S.Q i x) (S.Q j y-S.Q i x)
  rw [show S.X i-S.Q i x-(S.Q j y-S.Q i x) = S.X i-S.Q j y by abel] at e
  rw [e] at cmp
  rw [mul_assoc,← real_inner_smul_left,residual mi]
  linarith only [cmp]

theorem support (mi : i ∈ S.M) (mx : x ∈ i) (j : Finset S.label) (y : S.label) :
    2*S.r i*inner ℝ (normal S i x) (S.Q j y-S.Q i x) ≤ ‖S.Q j y-S.Q i x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (improved mi mx j y)

theorem chord (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    2*S.r i*inner ℝ (normal S i x) (S.Q i y-S.Q i x) = ‖S.Q i y-S.Q i x‖^2 := by
  have e : ‖S.X i-S.Q i y‖ = ‖S.X i-S.Q i x‖ :=
    ((S.s.mark _ mi).radius y my).trans ((S.s.mark _ mi).radius x mx).symm
  have f := congrArg (fun t : ℝ => t^2) e
  dsimp only at f
  rw [show S.X i-S.Q i y = S.X i-S.Q i x-(S.Q i y-S.Q i x) by abel,
    norm_sub_sq_real (S.X i-S.Q i x)] at f
  rw [mul_assoc,← real_inner_smul_left,residual mi]
  linarith only [f]

theorem line_cost (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : y ∈ j) :
    (inner ℝ (S.L x).u (S.X j-S.Q i x))^2 ≤
      ‖S.Q j y-S.Q i x‖^2 + S.r j*(‖S.Q j y-S.Q i x‖^2/S.r i +
        2*‖normal S i x-normal S j y‖ * ‖S.Q j y-S.Q i x‖) := by
  have b := improved mj my i x
  rw [← neg_sub (S.Q j y),inner_neg_right,norm_neg] at b
  have d := real_inner_le_norm (normal S j y-normal S i x) (S.Q j y-S.Q i x)
  rw [inner_sub_left,norm_sub_rev (normal S j y)] at d
  have h : 2*inner ℝ (normal S i x) (S.Q j y-S.Q i x) ≤ ‖S.Q j y-S.Q i x‖^2/S.r i := by
    rw [le_div_iff₀ (S.positive_r _ mi)]
    linarith only [support mi mx j y]
  linarith only [b,mul_le_mul_of_nonneg_left h (S.positive_r _ mj).le,
    mul_le_mul_of_nonneg_left d (S.positive_r _ mj).le]

end
end Voronoi.Breadth
