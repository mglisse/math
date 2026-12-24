import Voronoi.Rungs.Count

/-!
# A test point at the displacement predicted by the old normal
-/

namespace Voronoi.Nesting

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

/-- The signed component of the old chord along the second line. -/
def along (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  inner ℝ (S.L y).u (S.Q i y-S.Q i x)

theorem short (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    |along S i x y| ≤ length S i x y := by
  apply (abs_real_inner_le_norm ..).trans
  rw [(S.L y).unit,one_mul,length]

theorem lost (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    length S i x y ≤ |along S i x y| + Powers.width S i x y := by
  have b := span (S.L y).unit (S.Q i x-S.Q i y)
  rw [Stations.projected S i,norm_sub_rev,← neg_sub (S.Q i y),inner_neg_right,abs_neg] at b
  have a : ‖side S i y x‖ ≤ Powers.width S i x y := le_max_right ..
  unfold along length
  linarith! only [b,a]

/-- Transverse error from moving the same signed distance on each line. -/
def slip (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :=
  S.Q i y-S.Q j x + (Travel.step S i j x - along S i x y) • (S.L y).u

theorem slip_le (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    ‖slip S i j x y‖ ≤ Powers.width S i x y +
        |Travel.step S i j x| * ‖(S.L y).u-(S.L x).u‖ := by
  have e : slip S i j x y =
      -Height.h (S.L y).u (S.Q i x-S.Q i y) +
      (Travel.step S i j x) • ((S.L y).u-(S.L x).u) := by
    rw [slip,along,Height.horizontal,Height.alt,← neg_sub (S.Q i y) (S.Q i x),
      inner_neg_right,neg_smul,sub_smul,smul_sub,← Travel.travel]
    abel
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_neg,Stations.projected S i,norm_smul,Real.norm_eq_abs]
  exact add_le_add (le_max_right ..) le_rfl

/-- Test the old partner at the new station, changing its old axial
displacement in proportion to the change in radius. -/
def probe (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) (ρ₀ : ℝ) :=
  slip S i j x y + (ρ₀ * along S i x y) • (S.L y).u

theorem outside (mj : j ∈ S.M) (mx : x ∈ j) :
    2*S.r j*inner ℝ (normal S j x) (probe S i j x y ρ₀) ≤
      ‖probe S i j x y ρ₀‖^2 := by
  rw [probe,slip,add_assoc,← add_smul]
  exact Aspect.test_shift mj mx y i _

theorem old (e : S.Hit i x y) :
    2*S.r i*inner ℝ (normal S i x) (probe S i j x y ρ₀) =
      length S i x y^2 + 2*(Travel.step S i j x + (ρ₀-1)*along S i x y)*along S i x y := by
  have h := Travel.tangent e.mem x y
  have a := chord e.mem e.left e.right
  have b : inner ℝ (normal S i x) (S.Q i y-S.Q j x) =
      inner ℝ (normal S i x) (S.Q i y-S.Q i x) := by
    rw [← sub_sub_sub_cancel_right (S.Q i y) (S.Q j x) (S.Q i x),inner_sub_right,
      real_inner_comm (S.Q j x-S.Q i x),orth_foot,sub_zero]
  rw [probe,slip,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,b,real_inner_comm (S.L y).u,length,along]
  linarith only [a,congrArg (fun z => 2*(Travel.step S i j x +
    (ρ₀-1)*inner ℝ (S.L y).u (S.Q i y-S.Q i x))*z) h]

end
end Voronoi.Nesting
