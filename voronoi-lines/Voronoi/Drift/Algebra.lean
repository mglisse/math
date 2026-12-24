import Voronoi.Drift.Scale

/-!
# Two scalar consequences of the earlier supporting chord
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

/-- The factor μ = L - 1/L vanishes at equal radii. -/
theorem factors (l : 1 ≤ L) : ∃ μ, 0 ≤ μ ∧ μ ≤ L ∧ L^2 = 1+L*μ := by
  have p := one_pos.trans_le l
  refine ⟨L-1/L,sub_nonneg.mpr ?_,sub_le_self _ (by positivity),?_⟩
  · rw [div_le_iff₀ p]
    exact one_le_mul_of_one_le_of_one_le l l
  field_simp
  ring

theorem limit (l : 1 ≤ L) (m₀ : 0 ≤ μ) (b : μ ≤ L)
    (pa : 0 ≤ A)
    (f : L*μ*d^2 ≤ 4*A^2+8*L*A*d) : μ*d ≤ 9*A := by
  have x := mul_le_mul_of_nonneg_right b (sq_nonneg A)
  have w := mul_le_mul_of_nonneg_left f m₀
  by_contra! deny
  have g : 0 < μ*d - 9*A := sub_pos.mpr deny
  linarith only [mul_nonneg (one_pos.trans_le l).le (sq_nonneg A),
    mul_nonneg (one_pos.trans_le l).le (mul_nonneg pa g.le),
    mul_pos (one_pos.trans_le l) (sq_pos_of_pos g),w,x]

end
end Voronoi.Drift
