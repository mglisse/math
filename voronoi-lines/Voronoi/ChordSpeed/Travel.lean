import Voronoi.Travel.Switch

/-!
# Two contacts that travel in opposite directions
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

def span (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) := ‖S.Q i y-S.Q i x‖

def speed (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  span S i x y / S.r i

theorem flip (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    span S i x y = span S i y x := norm_sub_rev _ _

theorem speed_eq (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    speed S i x y = speed S i y x := by rw [speed,speed,flip]

structure Out (S : Sample R3 χ) (T : ℝ) (i j : Finset S.label) (x y : S.label) : Prop where
  left : Visit S T i j x
  right : Visit S T i j y
  travel : ∃ a b, a ≠ b ∧ Advance S i j x a ∧ Advance S i j y b

theorem Out.symm (p : Out S T i j x y) : Out S T i j y x := by
  obtain ⟨a,b,c,u,v⟩ := p.travel
  exact ⟨p.right,p.left,b,a,c.symm,v,u⟩

theorem large (p : Advance S i j x a) :
    1000000*S.d i ≤ |step S i j x| := by
  apply p.amount.trans
  cases a
  · exact neg_le_abs _
  exact le_abs_self _

end
end Voronoi.ChordSpeed
