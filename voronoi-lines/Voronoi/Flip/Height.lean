import Voronoi.Flip.Project
import Voronoi.Flip.Change

/-!
# Lifting an empty disk to see the same pair at a prescribed angle
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

/-- For a disk of radius 1 let B ≥ 1 be the desired radius of the sphere. -/
def alt (B : ℝ) := Real.sqrt (B^2-1)

theorem alt_sq (h : 1 ≤ B) : alt B ^ 2 = B^2-1 :=
  Real.sq_sqrt (by nlinarith)

def up (f : Frame R3) (B s : ℝ) := alt B • f.N + inward f s

theorem up_size (f : Frame R3) (s : ℝ) (h : 1 ≤ B) : ‖up f B s‖ = B := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ B)).mp
  have v := location f s 1 (alt B)
  rw [one_smul,alt_sq h] at v
  unfold up
  linarith

theorem angle (f : Frame R3) (s : ℝ) (h : 1 ≤ B) :
    1 ≤ B * ‖B⁻¹ • up f B s-f.N‖ ∧ B * ‖B⁻¹ • up f B s-f.N‖ ≤ 2 := by
  have p : 0 < B := by linarith
  have u : 0 ≤ alt B := Real.sqrt_nonneg _
  have g : alt B ≤ B := by nlinarith only [p,alt_sq h]
  have z : B-1 ≤ alt B := by nlinarith only [h,alt_sq h,u]
  rw [← Real.norm_of_nonneg p.le,← norm_smul,Real.norm_of_nonneg p.le,smul_sub,smul_inv_smul₀ p.ne']
  have d : ‖up f B s - B • f.N‖^2 = (alt B-B)^2+1 := by
    rw [up,show alt B • f.N + inward f s - B • f.N =
      (alt B-B) • f.N + (1:ℝ) • inward f s by module,location,one_pow]
  constructor
  · nlinarith only [d,sq_nonneg (alt B-B),norm_nonneg (up f B s - B • f.N)]
  · nlinarith only [d,g,z,mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 1 - (B-alt B) by linarith)]

theorem residual_size (p : 0 < s) (h : 1 ≤ B)
    (eq : X = s • up f B t) : ‖X‖ = s*B := by
  rw [eq,norm_smul,up_size f t h,Real.norm_eq_abs,abs_of_pos p]

theorem angles (p : 0 < s) (h : 1 ≤ B)
    (eq : X = s • up f B t) :
    1 ≤ B * ‖‖X‖⁻¹ • X-f.N‖ ∧ B * ‖‖X‖⁻¹ • X-f.N‖ ≤ 2 := by
  rw [residual_size p h eq,eq,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ p.ne',mul_one]
  exact angle f _ h

end
end Voronoi.Flip
