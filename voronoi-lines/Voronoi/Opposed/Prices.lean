import Voronoi.Opposed.Base

/-!
# Comparing origins at a common radius cutoff
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

theorem Board.origins (p : Board S T U σ F R) (h : 0 < i.val)
    (l : i.val + 2 ≤ j.val) (u : label e a = label f a) (bound : S.r (R j f) ≤ A) :
    dist (spot S R i e false) (spot S R i f false) ≤ 200*(A*rate S R i f) := by
  have g : i < j := Fin.lt_def.mpr (by omega)
  have s := p.compare h l u
  have d := p.gap h l u
  have pa := (S.positive_r _ (p.rows.hit j f).mem).trans_le bound
  have pe := (p.radius g e f).trans bound
  have pf := (p.radius g f f).trans bound
  have m := (p.diam h e a).trans (mul_le_mul pe s (p.positive h e).le pa.le)
  have v := (p.diam h f a).trans (mul_le_mul_of_nonneg_right pf (p.positive h f).le)
  have q := mul_le_mul_of_nonneg_right bound (p.positive h f).le
  have x := dist_triangle (spot S R i e false) (spot S R i e a) (spot S R i f false)
  have y := dist_triangle (spot S R i e a) (spot S R i f a) (spot S R i f false)
  rw [dist_comm (spot S R i e false) (spot S R i e a)] at x
  simp only [dist_eq_norm] at x y ⊢
  linarith only [m,v,q,x,y,d,mul_pos pa (p.positive h f)]

theorem Board.distance (p : Board S T U σ F R) (h : 0 < i.val) (l : i < j)
    (e : Edges F) (a : Bool) :
    S.r (R j e)*rate S R i e ≤ 16*‖spot S R j e a-spot S R i e a‖ ∧
    ‖spot S R j e a-spot S R i e a‖ ≤ 8*(S.r (R j e)*rate S R i e) := by
  rw [rate_eq S R i e a]
  exact TravelSpeed.distance p.thin (p.base h e a) (p.out l e a)

end
end Voronoi.Opposed
