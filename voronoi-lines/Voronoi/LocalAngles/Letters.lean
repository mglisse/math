import Voronoi.ColumnChoices.Density
import Voronoi.AngularScale.Coded

/-!
# The constant alphabet of geometric comparisons
-/

namespace Voronoi.LocalAngles

open Finset Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps Log.Cut.Overlap ColumnChoices Towers
open scoped Classical
noncomputable section

variable {c ε η J s : ℝ} {d k l m n q r : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

abbrev Letter := Bool × Bool × Bool

def key (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3)
    (i : Fin n) (e : S.label × S.label) : Letter :=
  (decide ((L e.1).station (observation X i e) ≤ (L e.2).station (observation X i e)),
   decide (positive X L i e),decide (AngleRules.offset L e.2 ≤ 2*AngleRules.offset L e.1))

variable {a : Letter} {i : Fin n}

theorem first (h : key X L i e = a) :
    (directed L a.1 e.1).station (observation X i e) ≤
      (directed L a.1 e.2).station (observation X i e) := by
  subst a
  by_cases u : (L e.1).station (observation X i e) ≤ (L e.2).station (observation X i e)
  · simpa only [key,decide_eq_true u,directed,↓reduceIte] using u
  simp only [key,decide_eq_false u,directed,Bool.false_eq_true,↓reduceIte]
  simpa only [Site.rev,Site.station,inner_neg_left,neg_le_neg_iff] using (not_le.mp u).le

theorem second (h : key X L i e = a) : positive X (directed L a.1) i e ↔ a.2.1 = true := by
  subst a
  simp only [key,positive,Sectors.station,decide_eq_true_eq]

theorem third (h : key X L i e = a) :
    AngleRules.offset (directed L a.1) e.2 ≤ 2*AngleRules.offset (directed L a.1) e.1 ↔
      a.2.2 = true := by
  subst a
  simp only [key,AngleRules.offset,Sectors.station,decide_eq_true_eq]

end
end Voronoi.LocalAngles
