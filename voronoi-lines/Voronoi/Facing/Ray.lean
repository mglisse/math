import Voronoi.Facing.Side

/-!
# From contact normals to the actual rays of observation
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

theorem projected (f : Frame R3) (A : ℝ) (X : R3) :
    ‖Height.h f.N X - A • f.T‖ ≤ ‖X-f.N-A • f.T‖ := by
  have t := Height.h_bound f.normN (X-f.N-A • f.T)
  have n : Height.h f.N f.N = 0 := by
    rw [Height.horizontal,Height.alt,f.NN,one_smul,sub_self]
  have e : Height.h f.N f.T = f.T := by
    rw [Height.horizontal,Height.alt,f.NT,zero_smul,sub_zero]
  rwa [map_sub,map_sub,map_smul,n,e,sub_zero] at t

theorem normalize (p : Setup c ε η J) (high : 100*c ≤ δ)
    (u : ‖T‖ = 1) (r₀ : 0 < r) (err : ‖X-r • T‖ ≤ 5*c*r) :
    ‖Frame.direction X-T‖ < δ := by
  have l := norm_le_norm_sub_add (r • T) X
  rw [norm_smul,Real.norm_of_nonneg r₀.le,u,mul_one,norm_sub_rev] at l
  have k : r ≤ 2*‖X‖ := by
    linarith only [l,err,mul_le_mul_of_nonneg_right p.tiny r₀.le,r₀]
  apply lt_of_mul_lt_mul_left _ (norm_nonneg X)
  linarith only [NearFoot.normalized u (by linarith only [k,r₀] : 0 < ‖X‖) r₀.le,
    err,mul_le_mul_of_nonneg_left k p.pos.le,mul_le_mul_of_nonneg_right high (norm_nonneg X),
    mul_pos p.pos r₀]

theorem ray_near (p : Setup c ε η J) (high : 100*c ≤ δ) (r₀ : 0 < r)
    (len : 0 < ‖X-f.N‖) (near : ‖Q‖ ≤ c*r*‖X-f.N‖)
    (t : ‖X-f.N - ‖X-f.N‖ • f.T‖ ≤ 4*c*‖X-f.N‖) :
    ‖Polar.ray f.N (Q+r • X)-f.T‖ < δ := by
  refine normalize p high f.normT (mul_pos r₀ len) ?_
  have eq : Height.h f.N (Q+r • X) - (r*‖X-f.N‖) • f.T =
      Height.h f.N Q + r • (Height.h f.N X - ‖X-f.N‖ • f.T) := by
    rw [map_add,map_smul,smul_sub,smul_smul,add_sub_assoc]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg r₀.le]
  linarith only [Height.h_bound f.normN Q,near,
    mul_le_mul_of_nonneg_left ((projected f _ _).trans t) r₀.le]

end
end Voronoi.Facing
