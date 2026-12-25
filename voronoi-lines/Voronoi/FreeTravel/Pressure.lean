import Voronoi.TravelBoxes.Price
import Voronoi.Paths.Caps
import Voronoi.Breadth.Caps

/-!
# A sufficient gap between all diameters and all pressures
-/

namespace Voronoi.FreeTravel

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Tier
open scoped Classical
noncomputable section

variable {d n m b h : ℕ} {S : Sample R3 (some d)}
variable {i j : Finset S.label} {I : Finset (Finset S.label)}
variable {a t : Finset S.label → ℝ} {x y : S.label}
variable {U N : R3} {c ε η J H D K R M θ : ℝ} {f g : ℕ → ℕ}

structure Pressure (S : Sample R3 (some d)) (M c H D : ℝ)
    (a t : Finset S.label → ℝ) : Prop extends Paths.Measurements S a t where
  pos : 0 < D
  cost : 1000000*M*D ≤ H
  short : ∀ i ∈ S.M, S.d i ≤ D
  small : ∀ i ∈ S.M, 64*a i ≤ c
  time : ∀ i ∈ S.M, H ≤ t i

namespace Pressure
variable (v : Pressure S M c H D a t) (u : 10000 ≤ M)
include v u

theorem large (m : i ∈ S.M) : 100000*D ≤ S.r i := by
  have b := v.toMeasurements.short m
  rw [v.size _ m] at b
  have r : t i ≤ 2*S.r i := by
    apply le_of_mul_le_mul_right _ (v.pa _ m)
    linarith only [b]
  linarith only [v.cost,v.pos,v.time _ m,mul_le_mul_of_nonneg_right u v.pos.le,r]

theorem thin (h : Paths.Near S a) : Travel.Thin S H := by
  have b := mul_le_mul_of_nonneg_right u v.pos.le
  have pt : 0 < H := by linarith only [v.cost,b,v.pos]
  have small (i) (m : i ∈ S.M) : H*a i ≤ S.d i :=
    (mul_le_mul_of_nonneg_right (v.time _ m) (v.pa _ m).le).trans_eq (v.size _ m).symm
  refine ⟨pt,fun i m => ?_,?_,?_⟩
  · linarith only [v.short _ m,v.cost,b,v.pos]
  · intro i m x k y l
    linarith only [mul_le_mul_of_nonneg_left (v.toMeasurements.across m k l) pt.le,
      mul_le_mul_of_nonneg_right (small _ m) (S.positive_d _ m).le]
  intro i m x k y l
  linarith only [mul_le_mul_of_nonneg_left (h _ m _ k _ l) pt.le,small _ m]

end Pressure

end
end Voronoi.FreeTravel
