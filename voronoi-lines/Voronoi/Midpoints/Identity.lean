import Voronoi.ShortPairs.Lengths

/-!
# Two empty balls tangent to the same pair of lines
-/

namespace Voronoi.Midpoints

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

/-- Change in twice the midpoint of the two contacts. -/
def motion (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :=
  S.Q j x + S.Q j y - (S.Q i x + S.Q i y)

theorem chord_vector (mi : i ∈ S.M) (x y : S.label) :
    S.r i • (normal S i x - normal S i y) = S.Q i y-S.Q i x := by
  rw [smul_sub,ContactOrder.residual mi,ContactOrder.residual mi]
  abel

theorem perpendicular (e : S.Hit i x y) :
    inner ℝ (normal S i x+normal S i y) (S.Q i y-S.Q i x) = 0 := by
  rw [← chord_vector e.mem,real_inner_smul_right,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_comm (normal S i y) (normal S i x),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,norm_normal e.mem e.left,norm_normal e.mem e.right]
  ring

theorem foot (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :
    inner ℝ (normal S j x) (motion S i j x y) +
    inner ℝ (normal S j x) (S.Q i y-S.Q i x) =
    inner ℝ (normal S j x) (S.Q j y-S.Q j x) := by
  have v := orth_foot S x j i j
  rw [real_inner_comm,inner_sub_right] at v
  simp only [motion,inner_sub_right,inner_add_right]
  linarith only [v]

/-- Project the motion onto the second chord. Only changes of normal
and the two old transverse components survive. -/
theorem identity (e : S.Hit i x y) (f : S.Hit j x y) :
    inner ℝ (S.Q j y-S.Q j x) (motion S i j x y) =
      S.r j*(inner ℝ (normal S i x-normal S j x) (side S i x y) -
        inner ℝ (normal S i y-normal S j y) (side S i y x)) := by
  have u := foot S i j x y
  have v := foot S i j y x
  rw [show motion S i j y x = motion S i j x y by unfold motion; abel,
    ← neg_sub (S.Q i y),← neg_sub (S.Q j y),inner_neg_right,inner_neg_right] at v
  have p := perpendicular e
  have q := perpendicular f
  rw [inner_add_left] at p q
  rw [← chord_vector f.mem,real_inner_smul_left,inner_sub_left,inner_sub_left,
    inner_sub_left,side,side,Stations.residual_dot S i x i,Stations.residual_dot S j x i,
    Stations.residual_dot S i y i,Stations.residual_dot S j y i,
    ← neg_sub (S.Q i y),inner_neg_right,inner_neg_right]
  congr 1
  linarith only [p,q,u,v]

end
end Voronoi.Midpoints
