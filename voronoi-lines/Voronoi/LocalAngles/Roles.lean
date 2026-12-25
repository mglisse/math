import Voronoi.LocalAngles.Cover

/-!
# Orienting by the permanent offsets and separating the roles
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

def length (k r : ℕ) := steps k*(span (11*r+1)+1)

theorem exposed (X : LocalSteps S c ε η J s w G n) (q : ℕ)
    (ready : LocalFrames.Ready Y c (k+1))
    (many : 2*Fintype.card S.label ≤ tower r) (size : length k r ≤ n) :
    Sparse univ G q (16*price k r) := by
  have pos : 0 < n := by
    refine lt_of_lt_of_le ?_ size
    unfold length steps
    positivity
  have diff ⦃x y⦄ (e : G x y) : S.color x ≠ S.color y :=
    (X.pin ⟨0,pos⟩ ⟨(x,y),e⟩).hit.ne_color
  refine AngularScale.orient_edges (D:=Y.1) diff ?_
  intro T a b roles sub low
  obtain ⟨Z⟩ := reorient X sub
  exact all_signs Z q ready roles low many size

end
end Voronoi.LocalAngles
