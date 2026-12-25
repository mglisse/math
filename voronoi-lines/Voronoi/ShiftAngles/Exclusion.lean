import Voronoi.ShiftAngles.Scale

/-!
# One family of directions for all shifted tests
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

open Filter
open scoped Topology

/-- All choices here are finite, except the existence of the small chart.
The chart is chosen separately for each test, before taking perturbations. -/
def Test (S : Sample R3 (some d)) (p : Polar.Parameters R3 q)
    {F : S.label → S.label → Prop} (core : Edges S F → Finset S.label)
    (row : Rows S F (need p d+1)) (w : S.label → Bool) (x y : S.label) :=
  ∃ W, S.Hit W x y ∧ chord S W x y ≤ S.r W ∧
    Nonempty (Patch S p (origin S W x y) core row w)

def Respects (Y : Layout S) (p : Polar.Parameters R3 q) :=
  ∀ ⦃F : S.label → S.label → Prop⦄ ⦃core : Edges S F → Finset S.label⦄
      ⦃row : Rows S F (need p d+1)⦄ ⦃w : S.label → Bool⦄ ⦃x y : S.label⦄,
    Test S p core row w x y → (labels S F).card ≤ 9*q+6 →
    ∀ ⦃r s⦄, RoleGraph S F r s → ∀ ⦃a z⦄, ¬ Orders S core row (chooseDir Y.1 w) a x y z

theorem uniform (S : Sample R3 (some d)) (sc : Scale p.ε p.K) :
    ∀ᶠ Y in 𝓝 (start S), Good Y (fun _ _ _ _ _ => True) → Respects Y p := by
  suffices ∀ᶠ Y in 𝓝 (start S), ∀ (F : S.label → S.label → Prop)
      (core : Edges S F → Finset S.label) (row : Rows S F (need p d+1))
      (w : S.label → Bool) (x y : S.label),
      Test S p core row w x y → Good Y (fun _ _ _ _ _ => True) →
      (labels S F).card ≤ 9*q+6 → ∀ ⦃r s⦄, RoleGraph S F r s →
      ∀ ⦃a z⦄, ¬ Orders S core row (chooseDir Y.1 w) a x y z from
    this.mono fun _ all good _ _ _ _ _ _ t => all _ _ _ _ _ _ t good
  refine eventually_all.mpr fun F => eventually_all.mpr fun core => eventually_all.mpr fun row =>
    eventually_all.mpr fun w => eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  by_cases t : Test S p core row w x y
  · obtain ⟨W,h,small,⟨g⟩⟩ := t
    obtain ⟨lo,hi⟩ := original h small
    filter_upwards [g.keep,ratio lo,ratio hi] with Y u a b _ good size r s roles _ _ m
    exact u.exclude good sc size roles a b m
  exact Eventually.of_forall fun _ h => (t h).elim

theorem directions (S : Sample R3 (some d)) (sc : Scale p.ε p.K) :
    ∃ Y : Layout S, Respects Y p := by
  obtain ⟨Y,h,g⟩ := Exposure.realize (uniform S sc)
  exact ⟨Y,h g⟩

end
end Voronoi.ShiftAngles
