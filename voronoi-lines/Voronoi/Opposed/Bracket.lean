import Voronoi.Opposed.Reverse

/-!
# Bracketing the earlier contact by the later two
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

theorem Board.between (p : Board S T U σ F R) (h : 0 < i.val)
    (l : i.val + 2 ≤ j.val) (u : label e a = label f a) :
    Travel.read U (σ a) (spot S R j f (!a)) ≤ Travel.read U (σ a) (spot S R i e a) := by
  have v := LocalTravel.adjacent p.rows p.test h l (e:=e) (f:=f) (meet u) (!a)
  have w := LocalTravel.any_start p.rows p.test e i (!a) a
  rw [p.swap,read_flip,read_flip] at v w
  linarith only [v,w,p.rows.pos i e]

theorem Board.bracket (p : Board S T U σ F R) (h : 0 < i.val)
    (l : i.val + 2 ≤ j.val) (u : label e a = label f a) :
    ‖spot S R j f a-spot S R i e a‖ ≤ 2*span S (R j f) (label f a) (label f (!a)) := by
  have s := separation p.test (p.advance (show i < j from Fin.lt_def.mpr (by omega)) u)
  have t := p.between h l u
  have v := projected_le p.cap.unit (σ a) (spot S R j f a) (spot S R j f (!a))
  rw [norm_sub_rev] at v
  unfold spot at t v ⊢
  unfold ChordSpeed.span
  rw [← u] at v ⊢
  linarith only [s,t,v]

end
end Voronoi.Opposed
