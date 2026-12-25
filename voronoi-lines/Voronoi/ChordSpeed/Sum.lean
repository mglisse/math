import Voronoi.ChordSpeed.Travel

/-!
# The two traveled distances add
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

theorem apart (p : 0 < D) (f : a ≠ b) (h : D ≤ orient a u) (l : D ≤ orient b v) :
    |v-u| = |v|+|u| := by
  cases a <;> cases b <;> try exact (f rfl).elim
  · change D ≤ -u at h
    change D ≤ v at l
    rw [abs_of_pos (by linarith : 0 < v-u),abs_of_pos (p.trans_le l),abs_of_neg (by linarith : u < 0)]
    ring
  change D ≤ u at h
  change D ≤ -v at l
  rw [abs_of_neg (by linarith : v-u < 0),abs_of_neg (by linarith : v < 0),abs_of_pos (p.trans_le h)]
  ring

theorem Out.sum (p : Out S T i j x y) :
    |step S i j y-step S i j x| = |step S i j y|+|step S i j x| := by
  obtain ⟨_,_,d,h,l⟩ := p.travel
  exact apart (mul_pos (by norm_num) (S.positive_d _ p.left.first)) d h.amount l.amount

theorem Out.large (p : Out S T i j x y) :
    1000000*S.d i ≤ |step S i j x| := by
  obtain ⟨_,_,_,h,_⟩ := p.travel
  exact ChordSpeed.large h

theorem Out.small (p : Out S T i j x y) : |step S i j x| ≤ T :=
  (Travel.length S i j x).symm.trans_le p.left.span

end
end Voronoi.ChordSpeed
