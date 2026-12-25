import Voronoi.Facing.Tangent

/-!
# Choosing the same side for an entire group of annuli
-/

namespace Voronoi.Facing

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {f : Frame R3}

theorem pointed (p : Setup c ε η J) (len : 0 < ‖W‖)
    (u : ‖V‖ = 1) (test : 2*c*‖W‖ ≤ inner ℝ V W)
    (side : 0 ≤ inner ℝ f.T V)
    (small : ‖residual f W‖ ≤ 7/4*c*‖W‖) :
    0 < inner ℝ W f.T := by
  have t := (real_inner_le_norm V (residual f W)).trans
    (by rw [u,one_mul]; exact small : _ ≤ 7/4*c*‖W‖)
  unfold residual at t
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm f.T V] at t
  exact pos_of_mul_pos_left (by linarith only [t,test,mul_pos p.pos len]) side

theorem close (p : Setup c ε η J) (len : 0 < ‖W‖)
    (u : ‖V‖ = 1) (test : 2*c*‖W‖ ≤ inner ℝ V W)
    (side : 0 ≤ inner ℝ f.T V)
    (small : ‖residual f W‖ ≤ 7/4*c*‖W‖) :
    ‖W - ‖W‖ • f.T‖ ≤ 4*c*‖W‖ := by
  have pos := pointed p len u test side small
  have t := abs_norm_sub_norm_le W (inner ℝ W f.T • f.T)
  rw [norm_smul,f.normT,mul_one,Real.norm_of_nonneg pos.le] at t
  refine (norm_sub_le_norm_sub_add_norm_sub W (inner ℝ W f.T • f.T) _).trans ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,f.normT,mul_one,abs_sub_comm]
  unfold residual at small
  linarith only [t,small,mul_pos p.pos len]

end
end Voronoi.Facing
