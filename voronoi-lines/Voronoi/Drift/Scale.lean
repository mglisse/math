import Voronoi.ContactOrder.Disparity
import Voronoi.ContactOrder.Support
import Voronoi.Stations.Obstacle
import Voronoi.Travel.Thin

/-!
# The geometric mean of the two radii
-/

namespace Voronoi.Drift

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
open Breadth Paths
variable {μ b₁ : ℝ}

/-- The factor L is the square root of the radius ratio. -/
structure Scale (r R L : ℝ) : Prop where
  pos : 0 < r
  big : 1 ≤ L
  sq : L^2*r = R

theorem scale (p : 0 < r) (s : r ≤ R) : ∃ L, Scale r R L := by
  refine ⟨Real.sqrt (R/r),p,Real.one_le_sqrt.mpr ((one_le_div p).mpr s),?_⟩
  rw [Real.sq_sqrt (div_pos (p.trans_le s) p).le,div_mul_cancel₀ _ p.ne']

namespace Scale
variable (b : Scale r R L)
include b

theorem posL : 0 < L := one_pos.trans_le b.big
theorem mul : L*(L*r) = R := by rw [← mul_assoc,← pow_two,b.sq]
theorem posR : 0 < R := b.mul ▸ mul_pos b.posL (mul_pos b.posL b.pos)

theorem weight (l : r*R*δ^2 ≤ D^2) (d : 0 ≤ D) : L*r*δ ≤ D := by
  apply le_of_sq_le_sq _ d
  rw [← b.sq] at l
  exact le_trans (le_of_eq (by ring)) l

theorem full (l : r*R*δ^2 ≤ D^2) (d : 0 ≤ D) : R*δ ≤ L*D := by
  rw [← b.mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.weight l d) b.posL.le

end Scale

end
end Voronoi.Drift
