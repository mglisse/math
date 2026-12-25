import Voronoi.Stations.Remote
import Voronoi.StationStars.Rows

/-!
# Chord lengths and signs independent of the origin
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

def len (T : Table S Z n) (i : Fin n) (e : Z) :=
  dist (contact T i e true) (contact T i e false)

def signed (S : Sample R3 (some d)) (I : Finset S.label) (x y : S.label) :=
  pos S I y - (S.L y).station (S.Q I x)

def flag (T : Table S Z n) (e : Z) (i : Fin n) :=
  decide (0 ≤ signed S (T.X i e) (T.l e).1 (T.l e).2)

theorem shift_pos (S : Sample R3 (some d)) (O : R3) (I : Finset S.label) (x y : S.label) :
    |pos (S.inUnits O one_pos) I y - signed S I x y| ≤ dist (S.Q I x) O := by
  have a := Local.axis_bound (S.L y).unit (S.Q I x-O)
  rw [real_inner_comm (S.L y).u,inner_sub_right] at a
  change |((S.L y).inUnits O 1).station (Site.moved O 1 (S.X I)) -
    ((S.L y).station (S.X I) - (S.L y).station (S.Q I x))| ≤ _
  rw [Site.station,Site.moved,inv_one,one_smul,inner_sub_right,Site.station,Site.station,dist_eq_norm]
  change |inner ℝ (S.L y).u (S.X I) - inner ℝ (S.L y).u O -
    (inner ℝ (S.L y).u (S.X I) - inner ℝ (S.L y).u (S.Q I x))| ≤ _
  rwa [sub_sub_sub_cancel_left]

theorem same_sign {r t : ℝ} (p : |r-t| < |r|) :
    decide (0 ≤ r) = decide (0 ≤ t) := by
  apply decide_eq_decide.mpr
  rcases le_total 0 r with l|l
  · rw [abs_of_nonneg l] at p
    have := (abs_lt.mp p).2
    exact iff_of_true l (by linarith)
  rw [abs_of_nonpos l] at p
  have := (abs_lt.mp p).1
  have q := (abs_nonneg _).trans_lt p
  exact iff_of_false (by linarith) (by linarith)

end
end Voronoi.StationBands
