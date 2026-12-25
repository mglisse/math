import Voronoi.LocalPlanes.Sparse
import Voronoi.Travel.Cones

/-!
# Reading travel in a perturbed direction
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

def aim (a : Bool) (V : R3) := if a then V else -V

theorem unit (a : Bool) (p : ‖V‖ = 1) : ‖aim a V‖ = 1 := by cases a <;> simp [aim,p]

theorem test (h : Cap S U) (v : ‖V‖ = 1) (u : ‖U-V‖ < 1/20) : Test S V := by
  refine ⟨by linarith only [v],?_⟩
  intro i l x f
  have e := real_inner_le_norm (U-V) (S.L x).u
  rw [(S.L x).unit,mul_one,inner_sub_left] at e
  linarith only [h.near _ l _ f,e,u]

theorem aim_test (h : Cap S U) (v : ‖N‖ = 1) (u : ‖aim a U-N‖ < 1/20) :
    Test S (aim a N) := by
  apply test h (unit a v)
  cases a
  · simpa only [aim,Bool.false_eq_true,if_false,← neg_add,sub_eq_add_neg,neg_neg,norm_neg]
      using u
  exact u

theorem read (q : R3) (a : Bool) (N : R3) :
    Travel.read (aim a N) a q = inner ℝ q N := by
  cases a <;> simp [Travel.read,orient,aim,real_inner_comm N q]

end
end Voronoi.LocalTravel
