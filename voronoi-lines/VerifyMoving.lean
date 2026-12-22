import Voronoi.Moving

open Voronoi.Kinetic Set
open scoped Classical in
example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 * (1 + Real.log (n:ℝ)) *
      (1 + Real.log (1 + Real.log (n:ℝ)))^k :=
  Voronoi.kinetic_delaunay_upper

#print axioms Voronoi.kinetic_delaunay_upper
#print axioms Voronoi.Moving.flat_vec
#print axioms Voronoi.Moving.branch
#print axioms Voronoi.Moving.persist
#print axioms Voronoi.Moving.transfer
#print axioms Voronoi.Moving.rep_eq
#print axioms Voronoi.Moving.lift_flips
#print axioms Voronoi.Moving.coords
#print axioms Voronoi.Moving.same_radius
#print axioms Voronoi.Moving.collinear
#print axioms Voronoi.Moving.nonzero
#print axioms Voronoi.Moving.independent
#print axioms Voronoi.Moving.vectors
#print axioms Voronoi.Moving.shift
#print axioms Voronoi.Moving.combine
#print axioms Voronoi.Moving.circ_diff
#print axioms Voronoi.Moving.axis
#print axioms Voronoi.Moving.gap_at
#print axioms Voronoi.Moving.gap_speed
#print axioms Voronoi.Moving.scaled_cd
#print axioms Voronoi.Moving.delta_cd
#print axioms Voronoi.Moving.system_cd
#print axioms Voronoi.Moving.delta_zero
#print axioms Voronoi.Moving.system_zero
#print axioms Voronoi.Moving.stretch_inv
#print axioms Voronoi.Moving.stretch_ct
#print axioms Voronoi.Moving.actual
#print axioms Voronoi.Moving.best
#print axioms Voronoi.Moving.components
#print axioms Voronoi.Moving.rank
#print axioms Voronoi.Moving.Witness.least
#print axioms Voronoi.Moving.Witness.forced
#print axioms Voronoi.Moving.stretch_inv'
#print axioms Voronoi.Moving.Witness.cell
