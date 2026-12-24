import Voronoi.Flip.Match

/-!
# Directions and inward normals in a plane
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

def length (s : ℝ) : ℝ := Real.sqrt (1+s^2)

theorem length_pos (s : ℝ) : 0 < length s := by unfold length; positivity

theorem length_sq (s : ℝ) : length s ^ 2 = 1+s^2 :=
  Real.sq_sqrt (by positivity)

theorem length_one (s : ℝ) : 1 ≤ length s := by
  nlinarith only [length_sq s,length_pos s,sq_nonneg s]

@[simp] theorem length_zero : length 0 = 1 := by simp [length]

@[fun_prop] theorem length_cont : Continuous length := by unfold length; fun_prop

def tangent (f : Frame R3) (s : ℝ) : R3 := (length s)⁻¹ • (f.e + s • f.T)

def inward (f : Frame R3) (s : ℝ) : R3 := (length s)⁻¹ • (f.T - s • f.e)

theorem tan_unit (f : Frame R3) (s : ℝ) : ‖tangent f s‖ = 1 := by
  unfold tangent
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (length_pos s)),inv_mul_eq_one₀
    (length_pos s).ne']
  have h := length_pos s
  symm
  apply (sq_eq_sq₀ (norm_nonneg _) h.le).mp
  simp [norm_add_sq_real,f.norme,f.normT,real_inner_smul_right,norm_smul,length_sq]

theorem in_unit (f : Frame R3) (s : ℝ) : ‖inward f s‖ = 1 := by
  unfold inward
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (length_pos s)),inv_mul_eq_one₀
    (length_pos s).ne']
  symm
  apply (sq_eq_sq₀ (norm_nonneg _) (length_pos s).le).mp
  simp [norm_sub_sq_real,f.norme,f.normT,real_inner_smul_right,norm_smul,length_sq,f.Te]

theorem perpendicular (f : Frame R3) (s : ℝ) :
    inner ℝ (inward f s) (tangent f s) = 0 := by
  simp [inward,tangent,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    f.Te,f.normT,f.norme]
  ring

theorem level (f : Frame R3) (s : ℝ) : inner ℝ f.N (inward f s) = 0 := by
  simp [inward,inner_sub_right,real_inner_smul_right,f.NT,f.Ne]

def line (f : Frame R3) (y s : ℝ) : Site R3 where
  p := (y / length s) • inward f s
  u := tangent f s
  unit := tan_unit f s
  orth := by rw [real_inner_smul_left,perpendicular,mul_zero]

theorem separate (p : s ≠ t) (f : Frame R3) :
    |inner ℝ (tangent f s) (tangent f t)| < 1 := by
  simp only [tangent,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    f.Te,f.eT,f.ee,f.TT,mul_zero,mul_one,zero_add,add_zero]
  have ls := length_pos s
  have lt := length_pos t
  rw [show (length s)⁻¹ + t * ((length s)⁻¹ * s) = (length s)⁻¹*(1+s*t) by ring,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ls),abs_of_pos (inv_pos.mpr lt),
    inv_mul_lt_iff₀ lt, inv_mul_lt_iff₀ ls]
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_one,mul_pow,length_sq,length_sq]
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr p)]

end
end Voronoi.Flip
