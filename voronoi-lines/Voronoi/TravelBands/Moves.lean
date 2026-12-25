import Voronoi.TravelBands.Ring

/-!
# One translated moving-pairs test per representative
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

theorem moving (p : Board S T U σ F R) (h : 0 < i.val) (v : Range S R i A s L H)
    (w : TravelNet.group (origin S R i) (scaleAt S R i A) k x y) :
    LiftedSlice.Moves (S.inUnits (origin S R i k) one_pos) (low (Opposed.rate S R i k) L)
      (high (Opposed.rate S R i k) H) x y := by
  obtain ⟨e,z,rfl,rfl⟩ := w
  intro t
  have g := p.rows.hit (s t) e
  refine ⟨R (s t) e,⟨g.mem,g.left,g.right,g.ne⟩,?_⟩
  intro x u
  rw [Bundle.translated_foot]
  rcases u with rfl|rfl
  · exact ring p h v z t false
  exact ring p h v z t true

theorem group (V : Motion χ) (p : Board S T U σ F R) (h : 0 < i.val) (v : Range S R i A s L H)
    (m : V.need ≤ b) (k : Edges F) :
    Sparse univ (TravelNet.group (origin S R i) (scaleAt S R i A) k) q (V.price b (levels S.n)) := by
  have z := p.positive h k
  exact V.cover q (S:=S.inUnits (origin S R i k) one_pos) m
    (fun t => (ordered v z t).1) (fun t => (ordered v z t).2)
    (fun _ _ l => gap v z l) (fun _ _ u => moving p h v u)

end
end Voronoi.TravelBands
