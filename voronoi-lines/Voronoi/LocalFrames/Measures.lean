import Voronoi.Sectors.Point
import Voronoi.RaySigns.Selection
import Voronoi.AngleRules.Apply
import Voronoi.AngularScale.Extract

/-!
# Data at the original observations, before choosing a frame
-/

namespace Voronoi.LocalFrames

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale Exposure Sectors
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k x y z u v a : S.label} {r s : Fin (S.k+2)} {V : Finset S.label}
variable {Y : Layout S} {safe : Safety S} {F : S.label → S.label → Prop}
variable {L : S.label → Site R3} {p : Polar.Parameters R3 q}
variable {W : Finset (S.label × S.label)} {o : Bool}
open Ribbon (Edges Rows)
variable {row : Rows S F n} {g : Prepared Y p row b o}

def labels (S : Sample R3 (some d)) (F : S.label → S.label → Prop) :=
  univ.filter (live F)

theorem mem : i ∈ labels S F ↔ live F i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Weak inequalities are enough throughout. At a successful step
the corresponding station comparisons are strict. -/
structure Measures (S : Sample R3 (some d)) {F : S.label → S.label → Prop}
    (row : Rows S F n) (W : Finset (S.label × S.label)) (L : S.label → Site R3) : Prop where
  sub : ∀ ⦃x b⦄, (x,b) ∈ W → F x b
  ref : ∀ ⦃x b⦄, (x,b) ∈ W → ∃ a, F a b ∧ a ≠ x ∧
    ∀ t, ∃ e, (L a).station (S.X (row t e)) ≤ (L x).station (S.X (row t e))
  forward : ∀ t e, (L e.val.1).station (S.X (row t e)) ≤ (L e.val.2).station (S.X (row t e))
  lower : ∀ ⦃x b⦄, F x b → AngleRules.offset L x ≤ AngleRules.offset L b
  division : (∀ ⦃x b⦄, F x b → AngleRules.offset L b ≤ 2*AngleRules.offset L x) ∨
    ((∀ ⦃x b⦄, F x b → 2*AngleRules.offset L x < AngleRules.offset L b) ∧
     ∀ t e u, 0 ≤ inner ℝ ((L e.val.2).p-(L e.val.1).p) (S.X (row t e)) →
       0 ≤ inner ℝ ((L u.val.2).p-(L u.val.1).p) (S.X (row t u)))

def theta (g : Prepared Y p row b o) (t : Fin b) := 4*(g.A t/2)
def Regular (g : Prepared Y p row b o) (t : Fin b) :=
  RaySigns.Safe g.f (directed Y.1 o) (labels S F) (g.A t/2) (p.L*g.C t)

def need (p : Polar.Parameters R3 q) (d : ℕ) := p.d.count + loss d (9*q+6)

end
end Voronoi.LocalFrames
