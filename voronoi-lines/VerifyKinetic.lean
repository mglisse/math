import Voronoi.Kinetic

open Voronoi.Kinetic
open scoped Classical in
example {n r : ℕ} (P : Fin n → Polynomial ℝ)
    (degree : ∀ i, (P i).natDegree ≤ 3) (z : Fin (r+1) → ℝ) (increasing : StrictMono z)
    (w : Fin (r+1) → Fin n) (change : ∀ i : Fin r, w i.castSucc ≠ w i.succ)
    (wins : ∀ i j, j ≠ w i → (P (w i)).eval (z i) < (P j).eval (z i)) (m : ℕ) :
    ∃ (a b : Fin (n+m+1) → EuclideanSpace ℝ (Fin 2)) (T : Finset ℝ),
      T.card = m*r ∧ ∀ t ∈ T, Flip (fun i s => a i + s • b i) t :=
  Voronoi.cubics_to_flips P degree z increasing w change wins m

#print axioms Voronoi.cubics_to_flips
#print axioms Voronoi.switch_zero
#print axioms Voronoi.Kinetic.point_x
#print axioms Voronoi.Kinetic.point_y
#print axioms Voronoi.Kinetic.Flip.relabel
#print axioms Voronoi.Kinetic.sq
#print axioms Voronoi.Kinetic.blue_gap
#print axioms Voronoi.Kinetic.red_gap
#print axioms Voronoi.Kinetic.blue_tie
#print axioms Voronoi.Kinetic.blue_high
#print axioms Voronoi.Kinetic.center_ct
#print axioms Voronoi.Kinetic.through
#print axioms Voronoi.Kinetic.response
#print axioms Voronoi.Kinetic.obs_eval
#print axioms Voronoi.Kinetic.obs_zero
#print axioms Voronoi.Kinetic.obs_angle
#print axioms Voronoi.Kinetic.Clean.symm
#print axioms Voronoi.Kinetic.Stable.cross_iff
#print axioms Voronoi.Kinetic.Event.zero
#print axioms Voronoi.Kinetic.Event.exact
#print axioms Voronoi.Kinetic.Event.row
#print axioms Voronoi.Kinetic.level_ct
#print axioms Voronoi.Kinetic.between
#print axioms Voronoi.Kinetic.Winners.many
#print axioms Voronoi.Kinetic.gap_level
#print axioms Voronoi.Kinetic.gap_cross
#print axioms Voronoi.Kinetic.gap_simple
#print axioms Voronoi.Kinetic.diff_blue
#print axioms Voronoi.Kinetic.Event.distinct
#print axioms Voronoi.Kinetic.Event.flip
#print axioms Voronoi.Kinetic.level_eq
#print axioms Voronoi.Kinetic.level_sub
#print axioms Voronoi.Kinetic.cross_self
#print axioms Voronoi.Kinetic.cross_zero
#print axioms Voronoi.Kinetic.level_zero
#print axioms Voronoi.Kinetic.separate
#print axioms Voronoi.Kinetic.apart_zero
#print axioms Voronoi.Kinetic.smooth
#print axioms Voronoi.Kinetic.speed_ct
#print axioms Voronoi.Kinetic.derivative_cross
#print axioms Voronoi.Kinetic.speed_zero
#print axioms Voronoi.Kinetic.unique_constant
#print axioms Voronoi.Kinetic.avoid
#print axioms Voronoi.Kinetic.shift_degree
#print axioms Voronoi.Kinetic.clean
#print axioms Voronoi.Kinetic.Regular.add
#print axioms Voronoi.Kinetic.affine
#print axioms Voronoi.Kinetic.unique_span
#print axioms Voronoi.Kinetic.System.draw
#print axioms Voronoi.Kinetic.Regular.step
#print axioms Voronoi.Kinetic.Winners.slide
#print axioms Voronoi.Kinetic.Winners.perturb
#print axioms Voronoi.Kinetic.near_imp
#print axioms Voronoi.Kinetic.Regular.stable
#print axioms Voronoi.Kinetic.Stable.row
