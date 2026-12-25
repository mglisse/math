import Voronoi.TravelBands.Radii

/-!
# Both contacts stay in the same ring
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

theorem ring (p : Board S T U σ F R) (h : 0 < i.val) (v : Range S R i A s L H)
    (w : TravelNet.Same (origin S R i) (scaleAt S R i A) k e) (t : Fin b) (a : Bool) :
    ‖spot S R (s t) e a-origin S R i k‖ ∈
      Set.Icc (low (Opposed.rate S R i k) L t) (high (Opposed.rate S R i k) H t) := by
  obtain ⟨d,u⟩ := p.from_origin h (v.after t) e a (A:=A) (O:=origin S R i k) w.close (v.small t e)
  obtain ⟨l,r⟩ := v.cover t e
  obtain ⟨c,z⟩ := speed_le v.pos w
  have x := mul_le_mul l c (p.positive h k).le (S.positive_r _ (p.rows.hit (s t) e).mem).le
  have y := mul_le_mul r z (p.positive h e).le ((v.lo t).trans_le (v.fit t)).le
  unfold low high
  exact ⟨by linarith only [x,d],by linarith only [y,u]⟩

end
end Voronoi.TravelBands
