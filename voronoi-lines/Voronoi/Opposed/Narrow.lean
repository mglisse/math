import Voronoi.Opposed.Bracket

/-!
# A speed on each edge after the first observation
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

def rate (S : Sample R3 χ) {F : S.label → S.label → Prop} (R : Ribbon.Rows S F n)
    (i : Fin n) (e : Edges F) := ChordSpeed.speed S (R i e) e.val.1 e.val.2

theorem rate_eq (S : Sample R3 χ) {F : S.label → S.label → Prop} (R : Ribbon.Rows S F n)
    (i : Fin n) (e : Edges F) (a : Bool) : rate S R i e = speed S (R i e) (label e a) (label e (!a)) := by
  cases a
  · rfl
  exact ChordSpeed.speed_eq S _ _ _

theorem Board.base (p : Board S T U σ F R) (h : 0 < i.val) (e : Edges F) (a : Bool) :
    ChordSpeed.Base S T (R i e) (label e a) (label e (!a)) :=
  (p.out (i:=⟨0,by omega⟩) (show (⟨0,by omega⟩ : Fin n) < i from h) e a).base p.thin

theorem Board.positive (p : Board S T U σ F R) (h : 0 < i.val) (e : Edges F) :
    0 < rate S R i e :=
  (p.base h e false).pace

theorem Board.diam (p : Board S T U σ F R) (h : 0 < i.val) (e : Edges F) (a : Bool) :
    ‖spot S R i e a-spot S R i e false‖ ≤ S.r (R i e)*rate S R i e := by
  rw [rate_eq S R i e false,(p.base h e false).eq]
  cases a
  · rw [sub_self,norm_zero]
    exact (p.base h e false).pos.le
  exact le_rfl

end
end Voronoi.Opposed
