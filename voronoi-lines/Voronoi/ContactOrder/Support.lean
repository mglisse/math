import Voronoi.ContactOrder.Lists

/-!
# Empty-ball comparisons with an earlier pair of contacts
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r u v : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

theorem power (c : j ∈ S.M) (p : x ∈ j) (i : Finset S.label) :
    ‖S.X j-S.Q i x‖^2 = (S.r j)^2 + ‖S.Q j x - S.Q i x‖^2 := by
  have t : S.X j-S.Q i x = S.Q j x-S.Q i x + S.r j • normal S j x := by
    rw [residual c]; abel
  rw [t,norm_add_sq_real,real_inner_smul_right,orth_foot,norm_smul,
    Real.norm_eq_abs,abs_of_pos (S.positive_r _ c),norm_normal c p]
  ring

theorem power_gap (v : S.Hit i x y) (j : Finset S.label) :
    2 * inner ℝ (S.X j-S.X i) (S.Q i y-S.Q i x) =
      ‖S.X j-S.Q i x‖^2 - ‖S.X j-S.Q i y‖^2 := by
  have t : ‖S.X i-S.Q i x‖ = ‖S.X i-S.Q i y‖ :=
    (S.s.mark _ v.mem).wins.radius v.left v.right
  have e := congrArg (·^2) t
  dsimp only at e
  rw [norm_sub_sq_real,norm_sub_sq_real] at e
  rw [inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real,norm_sub_sq_real]
  linarith only [e]

theorem support_left (v : S.Hit i x y) (c : j ∈ S.M) (p : x ∈ j) :
    2 * inner ℝ (S.X j-S.X i) (S.Q i y-S.Q i x) ≤ ‖S.Q j x-S.Q i x‖^2 := by
  rw [power_gap v,power c p]
  have z := S.ball c p i y
  have b : ‖S.X j-S.Q j x‖ = S.r j := (S.s.mark _ c).radius x p
  rw [b] at z
  linarith only [z]

theorem support_both (v : S.Hit i x y) (w : S.Hit j x y) :
    2 * inner ℝ (S.X j-S.X i) (S.Q i y-S.Q i x) =
      ‖S.Q j x-S.Q i x‖^2 - ‖S.Q j y-S.Q i y‖^2 := by
  rw [power_gap v,power w.mem w.left,power w.mem w.right]
  ring

theorem chord_alt (v : S.Hit i x y) :
    2*S.r i * inner ℝ (normal S i x) (S.Q i y-S.Q i x) =
      ‖S.Q i y-S.Q i x‖^2 := by
  have t : ‖S.X i - S.Q i y‖^2 = ‖S.X i - S.Q i x‖^2 :=
    congrArg (·^2) ((S.s.mark _ v.mem).wins.radius v.right v.left)
  rw [show S.X i-S.Q i y = (S.X i-S.Q i x)-(S.Q i y-S.Q i x) by abel,
      norm_sub_sq_real] at t
  rw [mul_assoc,← real_inner_smul_left,residual v.mem]
  linarith only [t]

theorem support_move (v : S.Hit i x y) (w : S.Hit j x y) :
    2 * inner ℝ (move S i j x) (S.Q i y-S.Q i x) +
        ((S.r j-S.r i)/S.r i)*‖S.Q i y-S.Q i x‖^2 =
      ‖S.Q j x-S.Q i x‖^2 - ‖S.Q j y-S.Q i y‖^2 := by
  rw [← support_both v w,move,inner_sub_left,real_inner_smul_left,← chord_alt v]
  have h := S.positive_r i v.mem
  field_simp
  ring

end
end Voronoi.ContactOrder
