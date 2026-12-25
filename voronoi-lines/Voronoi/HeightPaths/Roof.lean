import Voronoi.HeightPaths.Tail

/-!
# Upper bounds on contact height that can grow with station
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section


/-- The ceiling for contacts, measured from the separating station.
The same affine function applies on each side, going outwards. -/
structure Roof where
  base : ℝ
  slope : ℝ
  nonneg : 0 ≤ slope

namespace Roof

def flat (h : ℝ) : Roof := ⟨h,0,le_rfl⟩

def line (r : Roof) (a t : ℝ) := r.base + r.slope * (t-a)

/-- Stop at the original terminal station or where the ceiling
first reaches the chosen center height, whichever comes first. -/
def stop (r : Roof) (a b H : ℝ) :=
  if 0 < r.slope then min b (a+(H-r.base)/r.slope) else b

variable {r : Roof} {a b H t : ℝ}

theorem cap (r : Roof) (a b H : ℝ) : r.stop a b H ≤ b := by
  unfold stop
  split
  · exact min_le_left _ _
  exact le_rfl

theorem before (m : t < b) (w : r.line a t < H) : t < r.stop a b H := by
  unfold stop
  split
  case isTrue h =>
    refine lt_min m ?_
    have s : t-a < (H-r.base)/r.slope := (lt_div_iff₀' h).mpr (by unfold line at w; linarith)
    linarith
  exact m

theorem below (h : r.base ≤ H) (l : t ≤ r.stop a b H) : r.line a t ≤ H := by
  unfold line
  unfold stop at l
  split at l
  case isTrue w =>
    have s : t-a ≤ (H-r.base)/r.slope := by linarith only [(le_min_iff.mp l).2]
    linarith only [(le_div_iff₀' w).mp s]
  case isFalse w =>
    rw [le_antisymm (not_lt.mp w) r.nonneg,zero_mul,add_zero]
    exact h

theorem base_le (u : a ≤ t) (w : r.line a t ≤ H) : r.base ≤ H :=
  (le_add_of_nonneg_right (mul_nonneg r.nonneg (sub_nonneg.mpr u))).trans w

theorem retain (h : r.base ≤ H) (u : a ≤ b) : a ≤ r.stop a b H := by
  unfold stop
  split
  · exact le_min u (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) r.nonneg))
  exact u

end Roof

end
end Voronoi.HeightPaths
