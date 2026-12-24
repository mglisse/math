import Voronoi.ShortPairs.Growth

/-!
# Testing all lines from the earlier observation at the later centre
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

namespace Leap

variable (b : Leap S a t K O i j x y)
include b

theorem paid (wide : a i*S.d i ≤ E^2*‖side S i x y‖) :
    2*S.r j*angle S i j x*(a i*S.d i) ≤ (16*E*length S j x y)^2 := by
  have d := mul_le_mul_of_nonneg_left wide
    (mul_nonneg b.g.pr.le (show 0 ≤ angle S i j x from norm_nonneg _))
  have k := mul_le_mul_of_nonneg_left b.high (mul_nonneg (sq_nonneg E) b.g.pr.le)
  have e := congrArg (fun c => E^2*length S j x y*c) (rate_mul b.g.hit)
  dsimp only at e
  linarith only [e,k,d]

theorem cost (mz : z ∈ i) (wide : a i*S.d i ≤ E^2*‖side S i x y‖) :
    (inner ℝ (S.L z).u (S.X j-S.Q i z))^2 ≤
      ‖S.Q i z-S.Q j x‖^2+(16*E*length S j x y)^2 := by
  have h : 0 ≤ inner ℝ (normal S i x) (S.Q i z-S.Q i x) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*S.r i by have := b.f.pr; positivity)
    rw [chord b.f.hit.mem b.f.hit.left mz]
    exact sq_nonneg _
  have g : -inner ℝ (normal S j x) (S.Q i z-S.Q j x) ≤ angle S i j x*(a i*S.d i) := by
    have d := real_inner_le_norm (normal S i x-normal S j x) (side S i x z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (b.p.band_top b.f.hit.mem b.f.hit.left mz) (norm_nonneg _))
    rw [inner_sub_left,side,Stations.residual_dot S i x i,Stations.residual_dot S j x j] at d
    unfold angle side
    linarith only [d,h]
  linarith only [mul_le_mul_of_nonneg_left g b.g.pr.le,b.paid wide,
    improved b.g.hit.mem b.g.hit.left i z]

theorem slope_cost (mz : z ∈ i) (pe : 1 ≤ E) (wide : a i*S.d i ≤ E^2*‖side S i x y‖) :
    S.r j*slope S j x z ≤ 2*S.d i + 18*E*length S j x y := by
  have u : |inner ℝ (S.L z).u (S.X j-S.Q i z)| ≤
      ‖S.Q i z-S.Q j x‖ + 16*E*length S j x y := by
    have l := b.g.pos
    have k := one_pos.trans_le pe
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [b.cost mz wide,mul_nonneg (norm_nonneg (S.Q i z-S.Q j x)) (mul_pos k l).le]
  have v : S.r j*slope S j x z ≤
      |inner ℝ (S.L z).u (S.X j-S.Q i z)| + ‖S.Q i z-S.Q j x‖ := by
    have t := abs_real_inner_le_norm (S.L z).u (S.Q i z-S.Q j x)
    rw [(S.L z).unit,one_mul] at t
    rw [slope,← abs_of_pos b.g.pr,← abs_mul,← real_inner_smul_right,
      ContactOrder.residual b.g.hit.mem,
      ← sub_add_sub_cancel (S.X j) (S.Q i z) (S.Q j x),inner_add_right]
    exact (abs_add_le _ _).trans (add_le_add le_rfl t)
  have w := b.f.drift b.g (by linarith only [b.big,b.f.pos])
  linarith only [v,u,Aspect.span b.f.hit.mem b.f.hit.left mz,
    norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (S.Q i x) (S.Q j x),
    w,b.g.pos,mul_le_mul_of_nonneg_right pe b.g.pos.le]

theorem late (mz : z ∈ i) : 10000*S.r i*slope S j x z ≤ S.d i := by
  obtain ⟨E,pe,short,wide⟩ := b.f.wide
  apply le_of_mul_le_mul_left _ b.g.pr
  have v : S.r i*length S j x y ≤ 4*S.r j*length S i x y := by
    rw [← rate_mul b.g.hit,← rate_mul b.f.hit]
    linarith only [mul_le_mul_of_nonneg_left b.rates.2 (mul_pos b.f.pr b.g.pr).le]
  linarith only [mul_le_mul_of_nonneg_left (b.slope_cost mz pe wide) b.f.pr.le,
    mul_le_mul_of_nonneg_right b.radii b.f.pd.le,
    mul_le_mul_of_nonneg_left short b.g.pr.le,
    mul_le_mul_of_nonneg_left v (zero_le_one.trans pe),mul_pos b.g.pr b.f.pd]

end Leap

end
end Voronoi.ShortPairs
