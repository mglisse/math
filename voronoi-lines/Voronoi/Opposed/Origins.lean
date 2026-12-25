import Voronoi.Opposed.Prices

/-!
# Comparing distances from any nearby origin
-/

namespace Voronoi.Opposed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A B : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}

theorem Board.from_origin (p : Board S T U σ F R) (h : 0 < i.val) (l : i < j)
    (e : Edges F) (a : Bool) {O : R3} (v : dist (spot S R i e false) O ≤ A*rate S R i e)
    (small : 10000000000000000*A ≤ S.r (R j e)) :
    S.r (R j e)*rate S R i e ≤ 32*‖spot S R j e a-O‖ ∧
    ‖spot S R j e a-O‖ ≤ 10*(S.r (R j e)*rate S R i e) := by
  have t := p.jump l e e
  have s := p.positive h e
  have x := mul_le_mul_of_nonneg_right t s.le
  have y := mul_le_mul_of_nonneg_right small s.le
  have u := dist_triangle (spot S R i e a) (spot S R i e false) O
  have w := dist_triangle (spot S R j e a) (spot S R i e a) O
  have z := dist_triangle (spot S R j e a) O (spot S R i e a)
  rw [dist_comm O] at z
  simp only [dist_eq_norm] at u v w z
  obtain ⟨d,f⟩ := p.distance h l e a
  have q := mul_pos (S.positive_r _ (p.rows.hit j e).mem) s
  constructor <;> linarith only [x,y,u,v,w,z,d,f,q,p.diam h e a]

end
end Voronoi.Opposed
