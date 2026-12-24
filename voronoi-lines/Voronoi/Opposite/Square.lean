import Voronoi.ShortPairs.Lengths
import Voronoi.Chords.Base

/-!
# Controlling a direction with a line that may have ceased to win
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

/-- The earlier projection can be tested at any later mark sharing x.
Keep the tangential square coming from optimizing on the entire line. -/
theorem square (h : S.Hit i x u) (mj : j ∈ S.M) (mx : x ∈ j) :
    (inner ℝ (S.L u).u (S.X j-S.Q i u))^2 ≤
      ‖S.Q i u-S.Q j x‖^2+2*S.r j*angle S i j x*‖side S i x u‖ := by
  have v : 0 ≤ inner ℝ (normal S i x) (S.Q i u-S.Q i x) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*S.r i by have := S.positive_r _ h.mem; positivity)
    rw [chord h.mem h.left h.right]
    exact sq_nonneg _
  have g : -inner ℝ (normal S j x) (S.Q i u-S.Q j x) ≤ angle S i j x*‖side S i x u‖ := by
    have d := real_inner_le_norm (normal S i x-normal S j x) (side S i x u)
    rw [inner_sub_left,side,Stations.residual_dot S i x i,Stations.residual_dot S j x j] at d
    unfold ShortPairs.angle side
    linarith only [d,v]
  linarith only [mul_le_mul_of_nonneg_left g (S.positive_r _ mj).le,
    improved mj mx i u]

theorem tangent (mj : j ∈ S.M) (W : R3) (x u : S.label) :
    S.r j*slope S j x u ≤ |inner ℝ (S.L u).u (S.X j-W)| + ‖W-S.Q j x‖ := by
  have v := abs_real_inner_le_norm (S.L u).u (W-S.Q j x)
  rw [(S.L u).unit,one_mul] at v
  rw [ShortPairs.slope,← abs_of_pos (S.positive_r _ mj),← abs_mul,← real_inner_smul_right,
    ContactOrder.residual mj,← sub_add_sub_cancel (S.X j) W (S.Q j x),inner_add_right]
  exact (abs_add_le _ _).trans (add_le_add le_rfl v)

/-- Testing both directions at distance T, in the equivalent form
obtained by completing a square. -/
theorem opposite (h : S.Hit i x u) (mj : j ∈ S.M) (mx : x ∈ j)
    (reach : ‖S.Q i u-S.Q j x‖ ≤ T) :
    T*(S.r j*slope S j x u) ≤ 2*T^2+S.r j*angle S i j x*‖side S i x u‖ := by
  have k := sq_nonneg (T-|inner ℝ (S.L u).u (S.X j-S.Q i u)|)
  rw [sub_sq,sq_abs] at k
  have p := (norm_nonneg _).trans reach
  linarith only [square h mj mx,k,pow_le_pow_left₀ (norm_nonneg _) reach 2,
    mul_le_mul_of_nonneg_left (tangent mj (S.Q i u) x u) p,
    mul_le_mul_of_nonneg_left reach p]

end
end Voronoi.Opposite
