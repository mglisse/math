import Voronoi.PlaneCuts.Projection

/-!
# The set of possible crossing coordinates at a given height
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section


open RealAlgebra.Context

variable {n : ℕ}

def possible (a : Gate.Test n) (t z : ℝ) :=
  ∃ X, (a.holds X ∧ a.rise X = t) ∧ a.G.angle (a.L a.i) (a.L a.j) X = z

theorem center {W R : Type*} [CommRing R] {K : RealAlgebra.Context (Gate.Test n) W R}
    {X : Gate.Test n → W → R3} {t z : Gate.Test n → W → ℝ}
    (x : K.vector X) (p : K.scalar t) (q : K.scalar z) :
    K.formula (fun a w => (a.holds (X a w) ∧ a.rise (X a w) = t a w) ∧
      a.G.angle (a.L a.i) (a.L a.j) (X a w) = z a w) :=
  (Gate.Test.test_formula x p).and
    (crossing (D:=K) (fun a => a.G) (x.foot fun a => a.L a.i) (x.foot fun a => a.L a.j) q)

theorem at_height {W R : Type*} [CommRing R] {K : RealAlgebra.Context (Gate.Test n) W R}
    {t z : Gate.Test n → W → ℝ} (p : K.scalar t) (q : K.scalar z) :
    K.formula (fun a w => possible a (t a w) (z a w)) := by
  apply exists_space
  exact center K.last_space p.lift.lift.lift q.lift.lift.lift

theorem formula (n : ℕ) :
    (line (Gate.Test n)).next.formula (fun a w => possible a w.1 w.2) :=
  at_height (scalar_line _).lift (line _).last

theorem choices (n : ℕ) :
    ∃ p m : ℕ, 1 ≤ p ∧ Nonempty (Choices (possible (n:=n)) p m) :=
  ThomCuts.choices _ (formula n)

end
end Voronoi.PlaneCuts
