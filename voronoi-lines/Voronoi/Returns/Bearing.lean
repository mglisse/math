import Voronoi.Returns.Point
import Voronoi.Bundle.Frames

/-!
# Upper bound on a turn from two occurrences of the same pair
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

/-- Change of viewing direction detected by one fixed point at both marks. -/
theorem bearing (mi : i ∈ S.M) (mj : j ∈ S.M) (mx : x ∈ i) (my : x ∈ j)
    (cap : ‖normal S i x-normal S j x‖ ≤ 1) (W : R3)
    (p : 0 < H) (u : H/3 ≤ ‖(S.L x).residual W‖) :
    H*‖normal S i x-normal S j x‖ ≤ 24*(
        |inner ℝ ((S.L x).residual W) (normal S i x)|+
        |inner ℝ ((S.L x).residual W) (normal S j x)|) := by
  have n : 2*|inner ℝ (S.L x).u ((S.L x).residual W)| ≤ ‖(S.L x).residual W‖ := by
    simp
  have f := Bundle.bearing (by positivity : 0 < H/3) (S.L x).unit u n
    (norm_normal mi mx) (norm_normal mj my) cap
  rw [normal_orth,normal_orth,abs_zero] at f
  linarith only [f]

private theorem weighted (r₀ : 0 < r) (r₁ : 0 < R)
    (l : D^2 ≤ 16*r*H*δ) (u : H*δ ≤ 24*(A+B)) (f : 2*r*A ≤ L) (g : 2*R*B ≤ T) :
    R*D^2 ≤ 192*(R*L+r*T) := by
  linarith only [mul_le_mul_of_nonneg_left l r₁.le,
    mul_le_mul_of_nonneg_left u (mul_pos r₀ r₁).le,
    mul_le_mul_of_nonneg_left f r₁.le,mul_le_mul_of_nonneg_left g r₀.le]

theorem Cut.square (b : Cut S a i z I) (p : Measurements S a t) (mi : i ∈ S.M)
    (mj : j ∈ S.M) (mx : x ∈ I) (my : y ∈ i \ I) (lx : x ∈ j) (ly : y ∈ j)
    (cap : ‖normal S i y-normal S j y‖ ≤ 1)
    (near : ‖S.Q i y-S.Q j y‖ ≤ S.d i) (far : 64*S.r i ≤ S.r j) :
    S.r j*S.d i^2 ≤ 192 * (S.r j*(5*S.d i*‖S.Q i y-S.Q i x‖) +
       S.r i*(‖S.Q j y-S.Q j x‖*(6*S.d i+‖S.Q j y-S.Q j x‖))) := by
  obtain ⟨Q,u,v⟩ := b.point mi mx my
  have e := b.sub mx
  have h := (mem_sdiff.mp my).1
  let P := (S.L x).foot Q
  refine weighted (S.positive_r _ mi) (S.positive_r _ mj) (turn p mi mj h ly near far)
    (bearing mi mj h ly cap P (mul_pos (p.pa _ mi) (S.positive_d _ mi)) u) ?_ ?_
  · refine (projection mi e h Q).trans ?_
    rw [mul_comm (5*S.d i)]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [v,Aspect.span mi e h]) (norm_nonneg _)
  exact (projection mj lx ly Q).trans <| mul_le_mul_of_nonneg_left
    (by linarith only [v,near,norm_sub_le_norm_sub_add_norm_sub P (S.Q i y) (S.Q j y)])
    (norm_nonneg _)

end
end Voronoi.Returns
