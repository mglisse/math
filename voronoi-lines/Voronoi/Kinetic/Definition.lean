import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Transverse empty circles under planar motion
-/

namespace Voronoi.Kinetic

open scoped Topology
variable {α : Type}

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- At t four distinct points lie on the same empty circle. Follow
the circumcenter of the first three. The squared distance of the
fourth minus the squared circumradius has a simple zero. -/
def FlipAt (U : α → ℝ → Plane) (t : ℝ) (x : Plane) : Prop :=
  ∃ (i j k l : α) (o : ℝ → Plane) (v : ℝ),
    o t = x ∧ U i t ≠ U j t ∧ U i t ≠ U k t ∧ U i t ≠ U l t ∧
    U j t ≠ U k t ∧ U j t ≠ U l t ∧ U k t ≠ U l t ∧
    ContinuousAt o t ∧
    (∀ᶠ s in 𝓝 t, dist (U j s) (o s)^2 = dist (U i s) (o s)^2 ∧
      dist (U k s) (o s)^2 = dist (U i s) (o s)^2) ∧
    dist (U l t) (o t)^2 = dist (U i t) (o t)^2 ∧
    (∀ h, h ≠ i → h ≠ j → h ≠ k → h ≠ l →
      dist (U i t) (o t)^2 < dist (U h t) (o t)^2) ∧
    v ≠ 0 ∧ HasDerivAt (fun s => dist (U l s) (o s)^2 - dist (U i s) (o s)^2) v t

def Flip (U : α → ℝ → Plane) (t : ℝ) := ∃ x, FlipAt U t x

end Voronoi.Kinetic
