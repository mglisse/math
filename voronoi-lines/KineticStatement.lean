import Mathlib

/-!
# Transverse empty Euclidean circles under constant-velocity planar motion
Statements only. The proofs are in KineticLower.lean and Voronoi/Flips.lean.
-/

namespace Voronoi
namespace Lower

noncomputable def inverseAckermann (n : ℕ) : ℕ := sInf {k : ℕ | n ≤ ack k k}

end Lower
namespace Kinetic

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

end Kinetic
open Lower Kinetic

theorem kinetic_delaunay_lower :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (a b : Fin n → EuclideanSpace ℝ (Fin 2)) (T : Finset ℝ),
      n^2*inverseAckermann n ≤ 30*T.card ∧
        ∀ t ∈ T, Flip (fun i s => a i + s • b i) t := by
  sorry

/-- Count transverse empty cocircularities by center and time.
Several events can occur at one time. The constant and the power
are independent of the positions, velocities and separation. -/
theorem kinetic_delaunay_double_log :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a b : Fin n → EuclideanSpace ℝ (Fin 2),
    let E := {x : ℝ × EuclideanSpace ℝ (Fin 2) |
      FlipAt (fun i s => a i + s • b i) x.1 x.2}
    E.Finite ∧ (E.ncard : ℝ) ≤ C * (n:ℝ)^2 *
      (1 + Real.log (1 + Real.log (n:ℝ)))^k := by
  sorry

end Voronoi
