import Voronoi.PlaneCuts.Static

/-!
# Selecting separators that work for every admissible crossing
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {α β ι : Type} {v w : α → β} {S : Finset α} {x y : ℝ} {e f : α}
variable {n m k h : ℕ} {a : Layer v w R3} {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ}
variable {C : Choices (possible (n:=4)) n m}

variable [LinearOrder α]

def chosen (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (e f : α) : Fin n :=
  (C.pick (problem v w a.G a.A a.s e f) a.H (a.tracks.values e f)
    (fun _ t => member t)).choose

omit [LinearOrder α] in
theorem separates (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (e f : α) :
    Separates (possible (problem v w a.G a.A a.s e f) a.H) (a.tracks.values e f)
      (C.cut (problem v w a.G a.A a.s e f) (chosen C a e f) a.H) :=
  (C.pick _ _ _ (fun _ t => member t)).choose_spec

def point (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (e f : α) :=
  C.cut (problem v w a.G a.A a.s e f) (chosen C a e f) a.H

theorem between (C : Choices (possible (n:=4)) n m)
    (u : x ∈ a.tracks.values e f) (r : y ∈ a.tracks.values f e) (l : a.tracks.before e f) :
    x ≤ point C a e f ∧ point C a e f ≤ y :=
  separates C a e f y (fun p => disjoint (a.tracks.unequal e f l) p (member r))
    (fun _ w => Tracks.consistent w r l) x u

def place (C : Choices (possible (n:=4)) n m) (a : Layer v w R3) (p : α × α) :=
  if a.tracks.before p.1 p.2 then point C a p.1 p.2 else point C a p.2 p.1

theorem sides (C : Choices (possible (n:=4)) n m)
    (u : x ∈ a.tracks.values e f) (r : y ∈ a.tracks.values f e) (ne : e ≠ f) :
    min x y ≤ place C a (e,f) ∧ place C a (e,f) ≤ max x y := by
  by_cases h : a.tracks.before e f
  · have l := Tracks.consistent u r h
    simpa [place,h,min_eq_left l.le,max_eq_right l.le] using between C u r h
  have g := (a.tracks.reverse f e ne.symm).mpr h
  have t := Tracks.consistent r u g
  simpa [place,h,min_eq_right t.le,max_eq_left t.le] using between C r u g

end
end Voronoi.PlaneCuts
