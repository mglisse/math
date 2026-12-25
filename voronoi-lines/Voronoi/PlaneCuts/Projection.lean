import Voronoi.PlaneCuts.Division

/-!
# The real coordinate of a projected crossing
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section

variable {A W R : Type*} [CommRing R] {D : RealAlgebra.Context A W R}
variable {X Y : A → W → R3} {u z l : A → W → ℝ} {g : A → Gate R3}
variable {n m k h : ℕ}

open RealAlgebra RealAlgebra.Context

theorem projection (G : A → Gate R3) (a : D.vector X) (c : D.scalar l) :
    D.formula (fun p w => ((G p).proj (X p w)).re = l p w) := by
  let V (p) (w) := X p w - (G p).O
  have v : D.vector V := a.sub (D.vector_const fun p => (G p).O)
  have f : D.formula (fun p w => ∃ d r : ℝ, ‖V p w‖ = d ∧ 1/d = r ∧
      ((G p).f.stereo (r • V p w)).1 = l p w) := by
    apply formula.exists_real
    apply formula.exists_real
    exact (norm v.lift.lift D.last.lift).and ((quotient (D.next.next.scalar_real 1)
      D.last.lift D.next.last).and (stereo G (v.lift.lift.smul D.next.last) c.lift.lift))
  refine f.congr ?_
  intro p w
  simp only [one_div]
  exact ⟨by rintro ⟨_,_,rfl,rfl,z⟩; exact z,fun z => ⟨_,_,rfl,rfl,z⟩⟩

theorem crossing (G : A → Gate R3) (a : D.vector X) (b : D.vector Y) (c : D.scalar l) :
    D.formula (fun p w => ((G p).proj ((G p).crossing (X p w) (Y p w))).re = l p w) := by
  let t (p) (w) := (G p).weight (X p w) (Y p w)
  let d (Z : A → W → R3) (p) (w) := (G p).dist (Z p w)
  have dist {Z} (p : D.vector Z) : D.scalar (d Z) :=
    (p.sub (D.vector_const fun p => (G p).O)) fun p => (G p).f.e
  have f : D.formula (fun p w => ∃ r : ℝ, t p w = r ∧
      ((G p).proj (Gate.point (X p w) (Y p w) r)).re = l p w) := by
    apply formula.exists_real
    exact (quotient (dist a).lift (((dist a).sub (dist b)).lift) D.last).and
      (projection G ((a.lift.smul ((D.next.scalar_real 1).sub D.last)).add
        (b.lift.smul D.last)) c.lift)
  exact f.congr fun _ _ => exists_eq_left'

end
end Voronoi.PlaneCuts
