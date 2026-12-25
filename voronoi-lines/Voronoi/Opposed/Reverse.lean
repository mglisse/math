import Voronoi.Opposed.Board

/-!
# Observations at either end of a shared edge
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

theorem Board.visit (p : Board S T U σ F R) (l : i < j)
    (u : label e a = label f a) :
    Visit S T (R i e) (R j f) (label e a) :=
  (p.close l e f).compare _
    ((p.rows.hit i e).mem_of (on_edge e a))
    ((p.rows.hit j f).mem_of (u.symm ▸ on_edge f a))

theorem Board.advance (p : Board S T U σ F R) (l : i < j)
    (u : label e a = label f a) :
    Advance S (R i e) (R j f) (label e a) (σ a) :=
  p.rows.gap l e f a (u.symm ▸ on_edge f a)

theorem Board.out (p : Board S T U σ F R) (l : i < j) (e : Edges F) (a : Bool) :
    Out S T (R i e) (R j e) (label e a) (label e (!a)) :=
  ⟨p.visit l rfl,p.visit l rfl,_,_,by rw [p.swap]; simp,p.advance l rfl,p.advance l rfl⟩

theorem meet (u : label e a = label f a) : Meet e.val f.val := by
  cases a
  · exact .inl u
  exact .inr u

theorem separation (t : Test S U) (v : Advance S I J x a) :
    ‖S.Q J x-S.Q I x‖ ≤ 2*(Travel.read U a (S.Q J x)-Travel.read U a (S.Q I x)) := by
  rw [Travel.length]
  have z := v.amount
  have d := S.positive_d _ v.first
  have h := mul_le_mul_of_nonneg_left (t.2 _ v.first _ v.a)
    (show 0 ≤ orient a (step S I J x) by linarith only [z,d])
  have g := congrArg (inner ℝ U) (Travel.travel S I J x)
  dsimp only at g
  rw [inner_sub_right,real_inner_smul_right] at g
  cases a <;> simp only [Travel.read,orient,Bool.false_eq_true,if_false,if_true] at h z ⊢
  · rw [abs_of_neg (by linarith only [z,d] : step S I J x < 0)]
    linarith only [h,g]
  rw [abs_of_pos (by linarith only [z,d] : 0 < step S I J x)]
  linarith only [h,g]

end
end Voronoi.Opposed
