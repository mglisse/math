import Voronoi.Opposed.Narrow

/-!
# Incident speed comparison and center distances
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

theorem Board.compare (p : Board S T U σ F R) (h : 0 < i.val)
    (l : i.val + 2 ≤ j.val) (u : label e a = label f a) :
    rate S R i e ≤ 128*rate S R i f := by
  have v := p.bracket h l u
  have d := p.base h e a
  have g : i < j := Fin.lt_def.mpr (by omega)
  have w := p.visit g u
  have a₀ := p.advance g u
  rw [rate_eq S R i e a,rate_eq S R i f a]
  unfold spot at v
  rw [u] at w a₀ d v ⊢
  exact TravelSpeed.neighbors p.thin d w a₀ (p.base h f a) (p.out g f a) v

theorem Board.gap (p : Board S T U σ F R) (h : 0 < i.val)
    (l : i.val + 2 ≤ j.val) (u : label e a = label f a) :
    ‖spot S R i e a-spot S R i f a‖ ≤ 16*(S.r (R j f)*rate S R i f) := by
  have v := p.bracket h l u
  have g : i < j := Fin.lt_def.mpr (by omega)
  rw [rate_eq S R i f a]
  unfold spot at v ⊢
  rw [u] at v ⊢
  exact TravelSpeed.nearby p.thin (p.base h f a) (p.out g f a) v

theorem Board.radius (p : Board S T U σ F R) (l : i < j) (e f : Edges F) :
    S.r (R i e) ≤ S.r (R j f) := by
  linarith only [p.jump l e f,S.positive_r _ (p.rows.hit i e).mem]

end
end Voronoi.Opposed
