import Voronoi.Returns.Travel
import Voronoi.Stations.Obstacle
import Voronoi.Travel.Thin

/-!
# Lower bound on the turn at a contact that barely moves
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

/-- Compare the two balls against one distant contact of the first ball.
The second ball can have any other winning lines. -/
theorem turn (p : Measurements S a t) (mi : i ∈ S.M) (mj : j ∈ S.M)
    (hx : x ∈ i) (lx : x ∈ j) (near : ‖S.Q i x-S.Q j x‖ ≤ S.d i)
    (far : 64*S.r i ≤ S.r j) :
    S.d i^2 ≤ 16*S.r i*(a i*S.d i)*‖normal S i x-normal S j x‖ := by
  obtain ⟨z,mz,u⟩ := Travel.distant mi x
  have n := norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (S.Q i x) (S.Q j x)
  have f : ‖S.Q i z-S.Q j x‖ ≤ 2*S.d i := by
    linarith only [n,near,Aspect.span mi hx mz]
  let W := (S.L x).residual (S.Q i z)
  have l := Breadth.chord mi hx mz
  rw [← Stations.residual_dot] at l
  have r := Breadth.support mj lx i z
  rw [← Stations.residual_dot] at r
  have b : 2*S.r i*inner ℝ (normal S j x) W ≤ S.d i^2/16 := by
    rcases le_total 0 (inner ℝ (normal S j x) W) with z₀|z₀
    · linarith only [mul_le_mul_of_nonneg_right far z₀,r,
        pow_le_pow_left₀ (norm_nonneg _) f 2]
    exact (mul_nonpos_of_nonneg_of_nonpos (by have := S.positive_r _ mi; positivity)
      z₀).trans (by positivity)
  have g : ‖W‖ ≤ a i*S.d i := (p.band _ mi).2 _ hx _ mz
  have h := (real_inner_le_norm (normal S i x-normal S j x) W).trans
    (mul_le_mul_of_nonneg_left g (norm_nonneg _))
  rw [inner_sub_left] at h
  linarith only [pow_le_pow_left₀ (S.positive_d _ mi).le u 2,l,b,sq_nonneg (S.d i),
    mul_le_mul_of_nonneg_left h (S.positive_r _ mi).le]

end
end Voronoi.Returns
