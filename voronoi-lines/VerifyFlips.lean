import Voronoi.Flips

open Voronoi.Kinetic Set
open scoped Classical in
example :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 *
      (1 + Real.log (1 + Real.log (n:ℝ)))^k :=
  Voronoi.kinetic_delaunay_double_log

open scoped Classical in
example : ∀ r : ℕ,
    ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 * ((fun x : ℝ => 1 + Real.logb 2 x)^[r] (max 2 (n:ℝ))) :=
  Voronoi.kinetic_delaunay_iterated

#print axioms Voronoi.Ranges.breadth
#print axioms Voronoi.Flips.by_breadth
#print axioms Voronoi.kinetic_delaunay_iterated
#print axioms Voronoi.kinetic_delaunay_double_log

#print axioms Voronoi.Flips.scaled_cd
#print axioms Voronoi.Flips.delta_cd
#print axioms Voronoi.Flips.zeros
#print axioms Voronoi.Flips.delta_sign
#print axioms Voronoi.Flips.wins
#print axioms Voronoi.Flips.Marked.continueAt
#print axioms Voronoi.Flips.Marked.diameter
#print axioms Voronoi.Flips.Marked.eligible
#print axioms Voronoi.Flips.simultaneous
#print axioms Voronoi.Flips.Represents.aff
#print axioms Voronoi.Flips.Represents.sub
#print axioms Voronoi.Flips.Represents.mul
#print axioms Voronoi.Flips.Represents.area_time
#print axioms Voronoi.Flips.Represents.square_time
#print axioms Voronoi.Flips.degree
#print axioms Voronoi.Flips.test_at
#print axioms Voronoi.Flips.shift
#print axioms Voronoi.Flips.incident
#print axioms Voronoi.Flips.foot
#print axioms Voronoi.Flips.residual
#print axioms Voronoi.Flips.pt_ct
#print axioms Voronoi.Flips.unit_ct
#print axioms Voronoi.Flips.contact_ct
#print axioms Voronoi.Flips.across_ct
#print axioms Voronoi.Flips.base_dist
#print axioms Voronoi.Flips.wide
#print axioms Voronoi.Flips.mark
#print axioms Voronoi.Flips.noncol
#print axioms Voronoi.Flips.Marked.size
#print axioms Voronoi.Flips.Marked.distinct
#print axioms Voronoi.Flips.Marked.tied
#print axioms Voronoi.Flips.Marked.unique
#print axioms Voronoi.Flips.Marked.polynomial
#print axioms Voronoi.Flips.times
#print axioms Voronoi.Flips.avoids
#print axioms Voronoi.Flips.separates
#print axioms Voronoi.Flips.on_line
#print axioms Voronoi.Flips.disjoint
#print axioms Voronoi.Flips.direction
#print axioms Voronoi.Flips.angle
#print axioms Voronoi.Flips.skew
