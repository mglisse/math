import Voronoi.ThomCuts.Choices
import Voronoi.Log.Test

/-!
# Polynomial tests for division and normalization
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {A W R : Type*} [CommRing R] {D : RealAlgebra.Context A W R}
variable {X Y : A → W → R3} {u z l : A → W → ℝ} {g : A → Gate R3}
variable {n m k h : ℕ}

open RealAlgebra RealAlgebra.Context

theorem quotient (a : D.scalar u) (b : D.scalar z) (c : D.scalar l) :
    D.formula (fun p w => u p w / z p w = l p w) := by
  refine ((b.zero.and c.zero).or (b.zero.not.and (a.eq (c.mul b)))).congr ?_
  intro p w
  by_cases r : z p w = 0
  · simp [r,eq_comm]
  simp [r,div_eq_iff r]

theorem norm (a : D.vector X) (c : D.scalar l) :
    D.formula (fun p w => ‖X p w‖ = l p w) :=
  ((a.norm_le c).and (a.le_norm c)).congr fun _ _ => le_antisymm_iff.symm

theorem stereo (G : A → Gate R3) (a : D.vector X) (c : D.scalar l) :
    D.formula (fun p w => ((G p).f.stereo (X p w)).1 = l p w) :=
  quotient (a (fun p => (G p).f.T)) ((D.scalar_real 1).sub (a (fun p => (G p).f.N))) c

end
end Voronoi.PlaneCuts
