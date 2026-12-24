import Voronoi.Returns.Separation
import Voronoi.Drift.Direction

/-!
# A long chord forces either radius growth or a large turn
-/

namespace Voronoi.Returns

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset S.label} {a t h w g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

theorem difference (mi : i ∈ S.M) (x y : S.label) :
    S.r i*inner ℝ (S.L y).u (normal S i x) =
      inner ℝ (S.L y).u (S.Q i y-S.Q i x) := by
  rw [← real_inner_smul_right,residual mi]
  have z : inner ℝ (S.L y).u (S.X i-S.Q i y) = 0 := (S.L y).residual_orth _
  rw [show S.X i-S.Q i x = S.X i-S.Q i y+(S.Q i y-S.Q i x) by abel,
      inner_add_right,z,zero_add]

theorem chord_length (mi : i ∈ S.M) (x y : S.label) :
    ‖S.Q i y-S.Q i x‖ ≤ ‖(S.L y).residual (S.Q i x)‖ +
      S.r i * |inner ℝ (S.L y).u (normal S i x)| := by
  let V := (S.L y).u
  let W := S.Q i x-S.Q i y
  have n := norm_add_le (Height.h V W) (Height.z V W • V)
  rw [Height.split,norm_smul,show ‖V‖ = 1 from (S.L y).unit,mul_one,Real.norm_eq_abs,
      Height.alt] at n
  unfold V W at n
  rw [show S.Q i y = (S.L y).foot (S.X i) from rfl,Bundle.residual] at n
  rw [← abs_of_pos (S.positive_r _ mi),← abs_mul,difference mi x,
      ← neg_sub (S.Q i x) (S.Q i y),inner_neg_right,abs_neg,norm_neg]
  exact n

theorem station_projection (p : Measurements S a t) (u : S.Hit i x y) (j : Finset S.label) :
    ‖(S.L y).residual (S.Q j x)‖ ≤
      6*a i*‖S.Q j x-S.Q i x‖ + a i*S.d i := by
  have z := shift p u.mem u.left u.right (S.Q j x)
  rw [← Bundle.residual (S.L x) (S.X j),show S.Q j x = (S.L x).foot (S.X j) from rfl,
    sub_self,map_zero,norm_zero,zero_add] at z
  exact z

theorem station_change (u : S.Hit i x y) (v : S.Hit j x y)
    (l : |inner ℝ (S.L y).u (normal S i x-normal S j x)| ≤ θ*‖normal S i x-normal S j x‖) :
    ‖S.Q j y-S.Q j x‖ ≤ ‖(S.L y).residual (S.Q j x)‖ +
      (S.r j/S.r i)*‖S.Q i y-S.Q i x‖ + θ*S.r j*‖normal S i x-normal S j x‖ := by
  have g : |inner ℝ (S.L y).u (normal S j x)| ≤
        |inner ℝ (S.L y).u (normal S i x)| + θ*‖normal S i x-normal S j x‖ := by
    rw [inner_sub_right,abs_sub_comm] at l
    have h := abs_sub_abs_le_abs_sub (inner ℝ (S.L y).u (normal S j x))
      (inner ℝ (S.L y).u (normal S i x))
    linarith only [h,l]
  have f : S.r i*|inner ℝ (S.L y).u (normal S i x)| ≤ ‖S.Q i y-S.Q i x‖ := by
    rw [← abs_of_pos (S.positive_r _ u.mem),← abs_mul,difference u.mem x]
    exact Height.z_bound (S.L y).unit _
  have g₁ := mul_le_mul_of_nonneg_left g (S.positive_r _ v.mem).le
  have g₂ : S.r j*|inner ℝ (S.L y).u (normal S i x)| ≤
      S.r j/S.r i*‖S.Q i y-S.Q i x‖ := by
    have r := S.positive_r _ u.mem
    have h := mul_le_mul_of_nonneg_left f (div_nonneg (S.positive_r _ v.mem).le r.le)
    rwa [← mul_assoc,div_mul_cancel₀ _ r.ne'] at h
  linarith only [chord_length v.mem x y,g₁,g₂]

theorem station (p : Measurements S a t) (u : S.Hit i x y) (v : S.Hit j x y) :
    ‖S.Q j y-S.Q j x‖ ≤
      (6*a i*‖S.Q j x-S.Q i x‖ + a i*S.d i) +
      (S.r j/S.r i)*‖S.Q i y-S.Q i x‖ +
        6*a i*S.r j*‖normal S i x-normal S j x‖ := by
  have l := Drift.transverse p u.mem u.left u.right (normal S i x-normal S j x)
    (by rw [inner_sub_right,normal_orth,normal_orth,sub_zero])
  exact (station_change u v l).trans (add_le_add (add_le_add (station_projection p u j) le_rfl) le_rfl)

end
end Voronoi.Returns
