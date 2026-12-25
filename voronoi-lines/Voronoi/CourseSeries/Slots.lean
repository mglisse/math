import Voronoi.CourseSeries.Single

/-!
# Finding an observation with a fixed contact and color
-/

namespace Voronoi.CourseSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

theorem anchor (cfg : Plan d b J c ε η R H) (r : Breadth.Course S c ε η R w tag val φ)
    (tall : ∀ i ∈ S.M, S.d i ≤ S.r i) (L : ℕ) :
    AnchorRows.Bound S w (gap H η) L (AnchorRows.slots q (b+1)) (AnchorRows.cost q (b+1) (J*·) L) := by
  intro Z β E V T Y p v
  have high : Fintype.card (Bool × Fin q)*(b+1) < AnchorRows.slots q (b+1) := Nat.lt_succ_self _
  refine LocalTilt.layers (Same T w Y (gap H η) tag) (fun _ m i => supply v tag m i)
    (Nat.succ_pos b) high ?_
  intro F sub t a fit
  exact single (u:=a) cfg r tall (p.restrict sub t) (fun _ m i => pick (fit _ m i))

end
end Voronoi.CourseSeries
