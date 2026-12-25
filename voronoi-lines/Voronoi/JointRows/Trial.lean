import Voronoi.Joint.Test
import Voronoi.LocalRings.Geometry
import Voronoi.GraphCopies.Sets

/-!
# Comparing times only across a common endpoint
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

variable (f : Family u α β)

/-- A copy has one reference mark. Edges have one observation in
each of b rounds. At each vertex the next round starts strictly after
all observations in the last one. Distant stars may run asynchronously. -/
structure Trial (E : Finset (γ × γ)) (b L : ℕ) (name : γ × γ → β)
    (v : γ → α) (q : γ → ι) (x : Fin b → γ × γ → ι) : Prop where
  ports : ∀ e ∈ E, ∀ a, v (side a e) = side a (f.port (name e))
  copies : ∀ a y r, (E.filter fun e => side a e = y ∧ name e = r).card ≤ L
  used : ∀ k, ∀ e ∈ E, f.row (x k e) = name e
  later : ∀ k l, k < l → ∀ e ∈ E, ∀ w ∈ E, ∀ a, side a e = side a w →
    u (x k e) < u (x l w)
  linked : ∀ k, ∀ e ∈ E, ∀ a, f.Linked (v (side a e)) (x k e) (q (side a e))

def Test (b L C : ℕ) :=
  ∀ ⦃γ : Type⦄ [Fintype γ] (E : Finset (γ × γ))
    (name : γ × γ → β) (v : γ → α) (q : γ → ι) (x : Fin b → γ × γ → ι),
    Trial f E b L name v q x → Cheap E C

end
end Voronoi.JointRows
