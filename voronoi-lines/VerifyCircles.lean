import Voronoi.Circles

open Voronoi.Kinetic

example : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    let s := sInf {j : ℕ | n ≤ hyperoperation 4 2 j}
    E.Finite ∧ E.ncard ≤ n^2 * 2^((s+2)^C) :=
  Voronoi.kinetic_delaunay_single_exp

example : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    let s := sInf {j : ℕ | n ≤ hyperoperation 4 2 j}
    E.Finite ∧ E.ncard ≤ n^2 * 2^2^((s+2)^C) :=
  Voronoi.kinetic_delaunay_two_exp

example : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    let s := sInf {j : ℕ | n ≤ hyperoperation 4 2 j}
    E.Finite ∧ E.ncard ≤ n^2 * 2^2^2^(C*(s+1)) :=
  Voronoi.kinetic_delaunay_uniform

#print axioms Voronoi.kinetic_delaunay_single_rate
#print axioms Voronoi.kinetic_delaunay_single_exp
#print axioms Voronoi.kinetic_delaunay_rate
#print axioms Voronoi.kinetic_delaunay_two_exp
#print axioms Voronoi.kinetic_delaunay_uniform
#print axioms Voronoi.BroadRows.samples
#print axioms Voronoi.Flips.by_breadth
