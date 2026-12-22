import Voronoi.Exponent.GeometricTests
import Voronoi.Exponent.GroupLink
import Voronoi.Exponent.Normalize
import Voronoi.Exponent.PairHits
import Voronoi.Endpoint.Unique

/-!
# Two measurements of the displacement between tangent spheres
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}

def band (S : Sample R3 χ) := ∀ i ∈ S.M, S.r i ∈ Set.Icc (1:ℝ) 2

def normal (S : Sample R3 χ) (i : Finset S.label) (x : S.label) :=
  (S.L x).normal (S.X i) (S.r i)

abbrev Data := R3 × R3

def point (S : Sample R3 χ) (x : S.label) (i : Finset S.label) : Data :=
  (S.Q i x, normal S i x)

theorem distance (S : Sample R3 χ) (x : S.label) (i j) :
    dist (point S x i) (point S x j) =
       max ‖S.Q i x - S.Q j x‖ ‖normal S i x - normal S j x‖ := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; rfl

theorem norm_normal (a : i ∈ S.M) (p : x ∈ i) : ‖normal S i x‖ = 1 :=
  Site.unit_normal (S.positive_r i a) ((S.s.mark _ a).radius _ p)

theorem normal_orth (S : Sample R3 χ) (i) (x) : inner ℝ (S.L x).u (normal S i x) = 0 := by
  simp [normal,Site.normal,real_inner_smul_right]

theorem residual (a : i ∈ S.M) (x : S.label) :
    S.r i • normal S i x = S.X i - S.Q i x := by
  rw [normal,Site.normal,smul_smul,mul_inv_cancel₀ (S.positive_r _ a).ne',one_smul]
  rfl

theorem center (a : i ∈ S.M) (x : S.label) :
    S.X i = S.Q i x + S.r i • normal S i x := by rw [residual a]; abel

theorem orth_foot (S : Sample R3 χ) (x : S.label) (i j l) :
    inner ℝ (S.Q i x - S.Q j x) (normal S l x) = 0 := by
  simp [Sample.Q,Site.foot,Site.atStation,inner_sub_left,
    real_inner_smul_left,normal_orth]

/-- The right side has no dependence on the common winner x. -/
theorem invariant (a : i ∈ S.M) (c : j ∈ S.M) (p : x ∈ i) (w : x ∈ j) :
    ‖S.Q i x-S.Q j x‖^2 + S.r i*S.r j*‖normal S i x-normal S j x‖^2 =
      ‖S.X i-S.X j‖^2 - (S.r i-S.r j)^2 := by
  have e : S.X i - S.X j =
      (S.Q i x-S.Q j x) + (S.r i • normal S i x - S.r j • normal S j x) := by
    rw [residual a,residual c]; abel
  rw [e,norm_add_sq_real,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      orth_foot,orth_foot,norm_sub_sq_real (S.r i • _),real_inner_smul_left,
      real_inner_smul_right,norm_smul,norm_smul,norm_sub_sq_real (normal S i x),
      norm_normal a p,norm_normal c w,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (S.positive_r _ a),abs_of_pos (S.positive_r _ c)]
  ring

end
end Voronoi.ContactOrder
