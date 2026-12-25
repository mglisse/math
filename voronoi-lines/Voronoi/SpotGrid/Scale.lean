import Voronoi.Spots.Order
import Voronoi.FourthGrid.Budget

/-!
# An order compatible with every fourth level in a grid of contacts
-/

namespace Voronoi.SpotGrid

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space FourthGrid
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}

/-- The order on contacts refines one level in four, beginning at
s+1. The fourth root of distance restores the original scale ratio. -/
def radius (f : Anchors.Grid S) (s : ℕ) : ℕ → ℝ
  | 0 => root (f.scale (s+1))/16
  | t+1 => root (f.scale (Spots.layer 4 s (t+1)))

theorem positive (f : Anchors.Grid S) (s t : ℕ) : 0 < radius f s t := by
  cases t
  · exact div_pos (pos (f.pos _)) (by norm_num)
  exact pos (f.pos _)

theorem jump (f : Anchors.Grid S) (t : ℕ) :
    root (f.scale (t+4)) = 16*root (f.scale t) := by
  rw [Spots.grid_growth]
  have p := f.pos t
  apply pow_left_inj₀ (pos (by positivity : 0 < 16^4*f.scale t)).le
    (mul_nonneg (by norm_num) (pos p).le) (by decide : 4 ≠ 0) |>.mp
  rw [power (by positivity),mul_pow,power p.le]

theorem step (f : Anchors.Grid S) (s t : ℕ) :
    radius f s (t+1) = 16*radius f s t := by
  cases t with
  | zero => simp [radius,Spots.layer]; ring
  | succ t =>
    rw [radius,radius,← jump]
    simp only [Spots.layer,Nat.succ_mul,add_assoc]

theorem cap (f : Anchors.Grid S) (a : s < 4) (t : ℕ) :
    radius f s t ≤ root (f.scale (Spots.layer 4 s t)) := by
  cases t
  · rw [radius,Spots.layer,div_le_iff₀ (by norm_num),mul_comm,←jump]
    exact Real.rpow_le_rpow (f.pos _).le (f.grow (by omega)) (by positivity)
  exact le_rfl

end
end Voronoi.SpotGrid
