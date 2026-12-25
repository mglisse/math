import Voronoi.Facing.Axes

/-!
# The component perpendicular to the third axis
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

def residual (f : Frame R3) (W : R3) := W - inner ℝ W f.T • f.T

theorem residual_bound (f : Frame R3) (W : R3) :
    ‖residual f W‖ ≤ |inner ℝ W f.N| + |inner ℝ W f.e| := by
  have a : residual f W = inner ℝ W f.N • f.N + inner ℝ W f.e • f.e := by
    unfold residual
    conv_lhs => lhs; rw [f.split W]
    abel
  rw [a]
  exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,f.normN,f.norme,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs])

theorem tangent (p : Setup c ε η J) (unit : ‖X‖ = 1) (cap : ‖X-f.N‖ ≤ c)
    (perp : inner ℝ U X = 0) (near : ‖U-f.e‖ ≤ c)
    (depth : |inner ℝ U f.N| ≤ c*c*‖X-f.N‖) :
    ‖residual f (X-f.N)‖ ≤ 7/4*c*‖X-f.N‖ := by
  have n : |inner ℝ (X-f.N) f.N| ≤ c*‖X-f.N‖/2 := by
    have q := norm_sub_sq_real X f.N
    rw [unit,f.normN] at q
    rw [inner_sub_left,f.NN]
    have w := mul_le_mul_of_nonneg_right cap (norm_nonneg (X-f.N))
    apply abs_le.mpr
    constructor <;> linarith only [q,w,sq_nonneg ‖X-f.N‖]
  have e : |inner ℝ (X-f.N) f.e| ≤ (c+c*c)*‖X-f.N‖ := by
    have a := (abs_real_inner_le_norm (U-f.e) (X-f.N)).trans
      (mul_le_mul_of_nonneg_right near (norm_nonneg _))
    rw [inner_sub_left,inner_sub_right,perp,real_inner_comm _ f.e] at a
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,
      (abs_le.mp depth).1,(abs_le.mp depth).2]
  refine (residual_bound f _).trans ?_
  linarith only [n,e,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.tiny p.pos.le)
    (norm_nonneg (X-f.N)),mul_nonneg p.pos.le (norm_nonneg (X-f.N))]

end
end Voronoi.Facing
