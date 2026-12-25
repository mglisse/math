import Voronoi.ShiftAngles.Translate

/-!
# Reading each comparison from a prescribed origin
-/

namespace Voronoi.ShiftAngles

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {f : Frame R3} {O P : R3} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F b} {core : Edges S F → Finset S.label}
variable {w : S.label → Bool}
open LocalFrames (need labels)

/-- The order measurement on each edge uses its own contact as origin.
There is no need to specify a common frame when taking this measurement. -/
def base (S : Sample R3 (some d)) {F : S.label → S.label → Prop}
    (core : Edges S F → Finset S.label) (e : Edges S F) :=
  S.Q (core e) e.val.1

def readAt (S : Sample R3 (some d)) {F : S.label → S.label → Prop}
    (core : Edges S F → Finset S.label)
    (row : Rows S F b) (t : Fin b) (e : Edges S F) := S.X (row t e)-base S core e

def chooseDir {α : Type} (L : α → Site R3) (w : α → Bool) (x : α) := directed L (w x) x

theorem choose_cont (w : S.label → Bool) (i : S.label) :
    Continuous (fun Y : Layout S => (chooseDir Y.1 w i).u) := by
  unfold chooseDir directed
  by_cases a : w i = true
  · simp only [a,if_true]; fun_prop
  simp only [a,Site.rev]; fun_prop

def axesAt (Y : Layout S) (O : R3) (w : S.label → Bool) (i : S.label) :=
  (chooseDir Y.1 w i).inUnits O 1

theorem same (Y : Layout S) (O : R3) (w : S.label → Bool) (i : S.label) :
    ((shift Y O).1 i).Same (axesAt Y O w i) := by
  have g : (Y.1 i).Same (chooseDir Y.1 w i) := Sectors.same _ _ _
  refine ⟨?_,g.2⟩
  simp only [shift,axesAt,Site.inUnits,g.foot]

structure Orders (S : Sample R3 (some d)) {F : S.label → S.label → Prop}
    (core : Edges S F → Finset S.label)
    (row : Rows S F b) (L : S.label → Site R3) (a x y z : S.label) : Prop where
  xy : F x y
  ay : F a y
  xz : F x z
  ax : a ≠ x
  yz : y ≠ z
  forward : ∀ t e, (L e.val.1).station (readAt S core row t e) ≤
    (L e.val.2).station (readAt S core row t e)
  earlier : ∀ t, ∃ e, (L a).station (readAt S core row t e) ≤
    (L x).station (readAt S core row t e)
  later : ∀ t, ∃ e, (L y).station (readAt S core row t e) ≤
    (L z).station (readAt S core row t e)

theorem readAt_eq (t : Fin b) (e : Edges S F) :
    readAt S core row t e = (here S (base S core e)).X (row t e) := by
  change _ = (1:ℝ)⁻¹ • (S.X _ - _)
  rw [inv_one,one_smul]
  rfl

end
end Voronoi.ShiftAngles
