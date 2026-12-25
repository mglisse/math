import Voronoi.ShiftAngles.Orders

/-!
# Simultaneous readings at the shifted origin and at each initial contact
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

structure Patch (S : Sample R3 (some d)) (p : Polar.Parameters R3 q) (O : R3)
    {F : S.label → S.label → Prop} (core : Edges S F → Finset S.label)
    (row : Rows S F b) (w : S.label → Bool) where
  f : Frame R3
  A : Fin b → ℝ
  C : Fin b → ℝ
  seq : Polar.Intervals p A C
  sees : ∀ t e, Sight (here S O) p f (A t) (C t) (row t e) e.val.1 e.val.2
  view : ∀ t e, Sight (here S (base S core e)) p f (A t) (C t) (row t e) e.val.1 e.val.2
  front : ∀ ⦃i⦄, live F i → 0 < inner ℝ (chooseDir S.L w i).u f.e

def theta (g : Patch S p O core row w) (t : Fin b) := 4*(g.A t/2)
def Regular (g : Patch S p O core row w) (Y : Layout S) (t : Fin b) :=
  RaySigns.Safe g.f (axesAt Y O w) (labels S F) (g.A t/2) (p.L*g.C t)

structure Held (g : Patch S p O core row w) (Y : Layout S) : Prop where
  kept : ∀ t e, Kept (shift Y O) p g.f (g.A t) (g.C t) (row t e) e.val.1 e.val.2
  front : ∀ ⦃i⦄, live F i → 0 ≤ inner ℝ (axesAt Y O w i).u g.f.e

open Filter
open scoped Topology

theorem Patch.keep (g : Patch S p O core row w) :
    ∀ᶠ Y in 𝓝 (start S), Held g Y := by
  have a : ∀ᶠ Y in 𝓝 (start S), ∀ t e,
      Kept (shift Y O) p g.f (g.A t) (g.C t) (row t e) e.val.1 e.val.2 :=
    shift_event (eventually_all.mpr fun t => eventually_all.mpr fun e => (g.sees t e).persists)
  have c : ∀ᶠ Y in 𝓝 (start S), ∀ i, live F i → 0 ≤ inner ℝ (axesAt Y O w i).u g.f.e := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : live F i
    · have co : Continuous (fun Y : Layout S => inner ℝ (chooseDir Y.1 w i).u g.f.e) :=
        (choose_cont w i).inner (continuous_const (y:=g.f.e))
      exact ((co.continuousAt (x:=start S)).eventually_const_lt
        (g.front h)).mono fun _ e _ => e.le
    exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [a,c] with Y e h
  exact ⟨e,fun _ => h _⟩

variable {g : Patch S p O core row w}

theorem Held.small (u : Held g Y) {t z : Fin b} (lt : z < t)
    (e : live F i) : Small g.f (axesAt Y O w i) p.ε (theta g t) := by
  have front := u.front e
  obtain ⟨j,a|a⟩ := e
  · let h : Edges S F := ⟨(i,j),a⟩
    exact Polar.Window.close g.seq lt (u.kept z h ∅) (u.kept t h ∅)
      (same _ _ _ i) front
  let h : Edges S F := ⟨(j,i),a⟩
  exact Polar.Window.close g.seq lt (LocalFrames.flip (u.kept z h ∅))
    (LocalFrames.flip (u.kept t h ∅)) (same _ _ _ i) front

theorem Held.stations (u : Held g Y) (good : Good Y safe) {t z : Fin b}
    (lt : z < t) (h : Regular g Y t) (a : live F i) (c : live F j) (ne : i ≠ j)
    (e : Edges S F) :
    (chooseDir Y.1 w i).station (readAt S core row t e) ≤
      (chooseDir Y.1 w j).station (readAt S core row t e) ↔
    statistic g.f (axesAt Y O w) (theta g t) i < statistic g.f (axesAt Y O w) (theta g t) j := by
  rw [readAt_eq]
  exact RaySigns.stations (L:=axesAt Y O w) (u.small lt a) (u.small lt c)
    ((good.skew.inUnits O one_pos).different ne.symm (same Y O w j) (same Y O w i))
    (h.direction j (LocalFrames.mem.mpr c) i (LocalFrames.mem.mpr a))
    (g.seq.pos _) (g.view t e).window

end
end Voronoi.ShiftAngles
