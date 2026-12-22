import Voronoi.ContactOrder.Basic

/-!
# Removing motion along the core normal
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}

/-- The later center minus the core center translated by the radius change. -/
def move (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) :=
  S.X j-S.X i - (S.r j-S.r i) • normal S i x

theorem travel (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) :
    S.X j-S.X i = move S i j x + (S.r j-S.r i) • normal S i x := by
  rw [move,sub_add_cancel]

theorem resolve (a : i ∈ S.M) (c : j ∈ S.M) (x : S.label) :
    move S i j x = S.Q j x-S.Q i x + S.r j • (normal S j x-normal S i x) := by
  rw [move,sub_smul,smul_sub,residual a,residual c]; abel

theorem length_sq (a : i ∈ S.M) (c : j ∈ S.M) (x : S.label) :
    ‖move S i j x‖^2 = ‖S.Q j x-S.Q i x‖^2 + (S.r j*‖normal S j x-normal S i x‖)^2 := by
  rw [resolve a c,norm_add_sq_real,real_inner_smul_right,inner_sub_right,
    orth_foot,orth_foot,norm_smul,Real.norm_eq_abs,abs_of_pos (S.positive_r _ c)]
  ring

theorem offsets (a : i ∈ S.M) (c : j ∈ S.M) (x : S.label) :
    ‖S.Q j x - S.Q i x‖ ≤ ‖move S i j x‖ ∧
    S.r j*‖normal S j x-normal S i x‖ ≤ ‖move S i j x‖ := by
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [length_sq a c] <;> first | exact le_add_of_nonneg_right (sq_nonneg _)
                                 | exact le_add_of_nonneg_left (sq_nonneg _)

theorem measured (a : i ∈ S.M) (c : j ∈ S.M) (x : S.label) (p : band S) :
    dist (point S x j) (point S x i) ≤ ‖move S i j x‖ ∧
    ‖move S i j x‖ ≤ 3 * dist (point S x j) (point S x i) := by
  obtain ⟨l,r⟩ := offsets a c x
  rw [distance]
  refine ⟨max_le l ((le_mul_of_one_le_left (norm_nonneg _) (p j c).1).trans r),?_⟩
  rw [resolve a c]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (S.positive_r _ c)]
  generalize ‖S.Q j x-S.Q i x‖ = u
  linarith only [le_max_left u ‖normal S j x-normal S i x‖,
    le_max_right u ‖normal S j x-normal S i x‖,
    mul_le_mul_of_nonneg_right (p j c).2 (norm_nonneg (normal S j x-normal S i x))]

theorem normal_dot (a : i ∈ S.M) (c : j ∈ S.M) (p : x ∈ i) (w : x ∈ j) :
    inner ℝ (move S i j x) (normal S i x) =
      -(S.r j*‖normal S j x-normal S i x‖^2)/2 := by
  rw [resolve a c,inner_add_left,orth_foot,real_inner_smul_left,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,norm_normal a p,norm_normal c w]
  ring

end
end Voronoi.ContactOrder
