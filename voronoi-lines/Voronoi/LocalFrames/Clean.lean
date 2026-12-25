import Voronoi.LocalFrames.GoodSteps

/-!
# Transferring the signs recorded before perturbing the observations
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

variable {t z : Fin b}

theorem Regular.stations (w : Regular g t) (lt : z < t) (good : Good Y safe)
    (a : live F i) (c : live F j) (ne : i ≠ j) (e : Edges S F) :
    (directed Y.1 o i).station (S.X (row (g.step t) e)) ≤
      (directed Y.1 o j).station (S.X (row (g.step t) e)) ↔
    statistic g.f (directed Y.1 o) (theta g t) i < statistic g.f (directed Y.1 o) (theta g t) j :=
  RaySigns.stations (small g lt a) (small g lt c)
    (good.skew.different ne.symm (Sectors.same _ _ _) (Sectors.same _ _ _))
    (w.direction j (mem.mpr c) i (mem.mpr a)) (g.seq.pos _) (at_row g t e)

theorem Regular.offsets (w : Regular g t) (lt : z < t)
    (a : F i j) (far : 2*AngleRules.offset (directed Y.1 o) i < AngleRules.offset (directed Y.1 o) j)
    (e : Edges S F) :
    0 ≤ inner ℝ ((directed Y.1 o j).p-(directed Y.1 o i).p) (S.X (row (g.step t) e)) ↔
      0 < P g.f (directed Y.1 o) (theta g t) i j :=
  RaySigns.offsets (small g lt (fst a)) (small g lt (snd a)) far
    (w.offset j (mem.mpr (snd a)) i (mem.mpr (fst a))) (g.seq.pos _) (at_row g t e)

end
end Voronoi.LocalFrames
