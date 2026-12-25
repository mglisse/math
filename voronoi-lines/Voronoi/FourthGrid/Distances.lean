import Mathlib.Topology.MetricSpace.Snowflaking
import Voronoi.LocalRings.Pair
import Voronoi.SpatialTree.Grid

/-!
# The fourth root metric turns factors of sixteen into factors of two
-/

namespace Voronoi.FourthGrid

open Finset Exponent.Spatial Exponent.Count Endpoint LocalRings Towers Tier
open scoped Classical
noncomputable section

variable {E α ι Z β : Type} [MetricSpace E] {S : Finset E}
variable {a c G K : ℝ} {D L b C h m : ℕ} {x y : E}
variable {A : α × α → Finset ι} {p : α → ι → E}

abbrev Space (E : Type) := Metric.Snowflaking E ((↑(4:ℕ) : ℝ)⁻¹) (by norm_num) (by norm_num)

def point : E ≃ Space E := Metric.Snowflaking.toSnowflaking

def root (a : ℝ) := a ^ ((↑(4:ℕ) : ℝ)⁻¹)

theorem power (pa : 0 ≤ a) : (root a)^4 = a :=
  Real.rpow_inv_natCast_pow pa (by decide)

theorem pos (pa : 0 < a) : 0 < root a := Real.rpow_pos_of_pos pa _

theorem fourth (x y : E) : dist (point x) (point y)^4 = dist x y :=
  power dist_nonneg

theorem undo (x y : Space E) : dist x y^4 = dist (point.symm x) (point.symm y) := by
  simpa only [Equiv.apply_symm_apply] using fourth (point.symm x) (point.symm y)

theorem le (pa : 0 ≤ a) (pc : 0 ≤ c) : a ≤ c ↔ a^4 ≤ c^4 :=
  (pow_le_pow_iff_left₀ pa pc (by decide : 4 ≠ 0)).symm

theorem double (pa : 0 < a) : root (16*a) = 2*root a := by
  have t := pos pa
  have u := pos (mul_pos (by norm_num : (0:ℝ) < 16) pa)
  apply le_antisymm
  · rw [le u.le (by positivity),power (by positivity),mul_pow,power pa.le]
    norm_num
  rw [le (by positivity) u.le,power (by positivity),mul_pow,power pa.le]
  norm_num

end
end Voronoi.FourthGrid
