import Voronoi.Flip.Plane

/-!
# Controlling both differences of unit vectors by the change of slope
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

theorem compare_unit (p : 1 ≤ s) (q : 1 ≤ t) (u : ‖X‖ = 1) (v : ‖Y‖ = 1) :
    ‖X-Y‖ ≤ ‖s • X-t • Y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have id : ‖s • X-t • Y‖^2 = (s-t)^2 + s*t*‖X-Y‖^2 := by
    simp only [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
      u,v,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have pq : 1 ≤ s*t := one_le_mul_of_one_le_of_one_le p q
  rw [id]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_left (sq_nonneg _) pq)

theorem tan_change (f : Frame R3) (s t : ℝ) :
    ‖tangent f s - tangent f t‖ ≤ |s-t| := by
  refine (compare_unit (length_one s) (length_one t) (tan_unit f s) (tan_unit f t)).trans ?_
  unfold tangent
  rw [smul_inv_smul₀ (length_pos s).ne',smul_inv_smul₀ (length_pos t).ne',
    add_sub_add_left_eq_sub,← sub_smul,norm_smul,f.normT,mul_one,Real.norm_eq_abs]

theorem in_change (f : Frame R3) (s t : ℝ) :
    ‖inward f s - inward f t‖ ≤ |s-t| := by
  refine (compare_unit (length_one s) (length_one t) (in_unit f s) (in_unit f t)).trans ?_
  unfold inward
  rw [smul_inv_smul₀ (length_pos s).ne',smul_inv_smul₀ (length_pos t).ne',
    sub_sub_sub_cancel_left,← sub_smul,norm_smul,f.norme,mul_one,Real.norm_eq_abs,abs_sub_comm]

end
end Voronoi.Flip
