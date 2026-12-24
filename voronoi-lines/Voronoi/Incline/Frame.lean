import Voronoi.Departure.Price

/-!
# A frame through one observed normal and a line direction
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}

def along (f : Frame R3) : Frame R3 where
  N := f.N
  T := f.e
  e := f.T
  normN := f.normN
  normT := f.norme
  norme := f.normT
  NT := f.Ne
  Ne := f.NT
  Te := f.eT
  split x := by
    rw [add_right_comm]
    exact f.split x

def opposite (f : Frame R3) : Frame R3 where
  N := f.N
  T := -f.T
  e := f.e
  normN := f.normN
  normT := (norm_neg _).trans f.normT
  norme := f.norme
  NT := by simp [f.NT]
  Ne := f.Ne
  Te := by simp [f.Te]
  split x := by simpa only [inner_neg_right,neg_smul,smul_neg,neg_neg] using f.split x

theorem frame (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (perp : inner ℝ v u = 0) :
    ∃ f : Frame R3, f.N = u ∧ f.e = v := by
  obtain ⟨f,n,t,_⟩ := Frame.euclidean.with_axes nu nv ((real_inner_comm ..).trans perp) u
  exact ⟨along f,n,t⟩

theorem vertical (unit : ‖u‖ = 1) (size : ‖u-f.N‖ ≤ 1/5) :
    |inner ℝ u f.N - 1| ≤ ‖u-f.N‖/10 := by
  have a := norm_sub_sq_real u f.N
  rw [unit,f.normN,one_pow] at a
  rw [abs_le]
  constructor <;> linarith only [a,sq_nonneg ‖u-f.N‖,norm_nonneg (u-f.N),
    mul_le_mul_of_nonneg_left size (norm_nonneg (u-f.N))]

theorem horizontal (unit : ‖u‖ = 1) (size : ‖u-f.N‖ ≤ 1/5) :
    ‖u-f.N‖ ≤ 2*(|inner ℝ u f.T|+|inner ℝ u f.e|) := by
  have a := f.norm_bound (u-f.N)
  rw [inner_sub_left,inner_sub_left,inner_sub_left,f.NT,f.Ne,f.NN,sub_zero,sub_zero] at a
  linarith only [vertical unit size,a,norm_nonneg (u-f.N)]

theorem near_axis (unit : ‖u‖ = 1) (front : 0 ≤ inner ℝ u f.e) :
    ‖u-f.e‖ ≤ 2*(|inner ℝ u f.N|+|inner ℝ u f.T|) := by
  have v := f.norm_bound u
  rw [unit,abs_of_nonneg front] at v
  have d := abs_real_inner_le_norm u f.e
  rw [unit,f.norme,one_mul] at d
  have w := f.norm_bound (u-f.e)
  rw [inner_sub_left,inner_sub_left,inner_sub_left,f.eN,f.eT,f.ee,sub_zero,sub_zero,
    abs_of_nonpos (sub_nonpos.mpr (le_trans (le_abs_self _) d))] at w
  linarith only [v,w]

theorem split_inner (f : Frame R3) (v u : R3) :
    inner ℝ v u = inner ℝ u f.N * inner ℝ v f.N + inner ℝ u f.T * inner ℝ v f.T +
      inner ℝ u f.e * inner ℝ v f.e := by
  calc
    _ = inner ℝ v (inner ℝ u f.N • f.N + inner ℝ u f.T • f.T + inner ℝ u f.e • f.e) :=
      congrArg (inner ℝ v) (f.split u)
    _ = _ := by simp only [inner_add_right,real_inner_smul_right]

end
end Voronoi.Incline
