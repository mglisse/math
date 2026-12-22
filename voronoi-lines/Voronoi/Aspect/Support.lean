import Voronoi.Breadth.Begin

/-!
# The cost of testing another point on a winning line
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

theorem span (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) :
    ‖S.Q i y-S.Q i x‖ ≤ S.d i := by
  rw [← dist_eq_norm]
  exact (S.s.mark _ mi).spread _ my _ mx

theorem test (mi : i ∈ S.M) (mx : x ∈ i) (z : S.label) (a : ℝ) :
    2*S.r i*inner ℝ (normal S i x) ((S.L z).atStation a-S.Q i x) ≤
      ‖(S.L z).atStation a-S.Q i x‖^2 := by
  have cmp : ‖S.X i-S.Q i x‖^2 ≤ ‖S.X i-(S.L z).atStation a‖^2 := by
    change ‖(S.L x).residual (S.X i)‖^2 ≤ _
    rw [Site.distance,Site.distance_decomposition]
    have w : (S.L z).score (S.X i) ≤ (S.L x).score (S.X i) := (S.s.mark _ mi).wins.win mx z
    linarith only [w,sq_nonneg (a-(S.L z).station (S.X i))]
  have e := norm_sub_sq_real (S.X i-S.Q i x) ((S.L z).atStation a-S.Q i x)
  rw [show S.X i-S.Q i x-((S.L z).atStation a-S.Q i x) = S.X i-(S.L z).atStation a by abel] at e
  rw [mul_assoc,← real_inner_smul_left,ContactOrder.residual mi]
  linarith only [e,cmp]

theorem test_shift (mi : i ∈ S.M) (mx : x ∈ i) (y : S.label)
    (j : Finset S.label) (a : ℝ) :
    2*S.r i*inner ℝ (normal S i x) ((S.Q j y-S.Q i x)+a • (S.L y).u) ≤
      ‖(S.Q j y-S.Q i x)+a • (S.L y).u‖^2 := by
  have e := test mi mx y ((S.L y).station (S.X j)+a)
  rw [Site.atStation,add_smul,← add_assoc,add_sub_right_comm] at e
  exact e

theorem station (L : Site R3) (X Y : R3) :
    ‖L.foot X-L.foot Y‖ ≤ ‖X-Y‖ := by
  rw [Site.foot,Site.foot,Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,L.unit,mul_one,Real.norm_eq_abs,Site.station,Site.station,← inner_sub_right]
  exact Height.z_bound L.unit _

theorem loss (mi : i ∈ S.M) (mx : x ∈ i) (my : y ∈ i) (T : R3) :
    2*S.r i*inner ℝ (normal S i x) ((S.L y).foot T-S.Q i x) =
      ‖(S.L y).foot T-S.Q i x‖^2-‖(S.L y).foot T-S.Q i y‖^2 := by
  have e : ‖S.X i-(S.L y).foot T‖^2 =
      ‖S.X i-S.Q i x‖^2+‖(S.L y).foot T-S.Q i y‖^2 := by
    have d : ‖S.X i-S.Q i x‖ = ‖(S.L y).residual (S.X i)‖ :=
      ((S.s.mark _ mi).radius x mx).trans ((S.s.mark _ mi).radius y my).symm
    rw [d,Site.distance,Site.foot,Site.distance_decomposition]
    change _ = _ + ‖(S.L y).atStation _-(S.L y).atStation _‖^2
    rw [Site.atStation,Site.atStation,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
      (S.L y).unit,mul_one,Real.norm_eq_abs,sq_abs]
  have z := norm_sub_sq_real (S.X i-S.Q i x) ((S.L y).foot T-S.Q i x)
  rw [show S.X i-S.Q i x-((S.L y).foot T-S.Q i x) = S.X i-(S.L y).foot T by abel] at z
  rw [mul_assoc,← real_inner_smul_left,ContactOrder.residual mi]
  linarith only [e,z]

end
end Voronoi.Aspect
