import Voronoi.PressureJump.Lengths

/-!
# Reading the specified short pairs from their two contacts
-/

namespace Voronoi.PressureJump

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows SpatialTree
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀}
variable {F₀ : Finset ↥S.M} {p q₀ : Finset S.label → ℝ}
variable {x₀ y₀ z₀ : ↥S.M → S.label} {u₀ : ↥S.M → Node f}
variable {r₀ : ↥S.M → ℤ} {b₀ : ↥S.M → ℕ} {g : Frame R3} {o' : Bool}
variable {P₀ : Stations.Data S.label} {w : Finset S.label → S.label → S.label → ℝ}

variable (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
variable (v₀ : Tight T V E L (fun _ => 0) (assignedLength F₀ x₀ y₀) Y H)
include v₀

theorem active (m₀ : e ∈ E) (i) :
    Annular.Used F₀ x₀ y₀ (T.X i e) (T.l e).1 (T.l e).2 := by
  have v (a) : dist (contact T i e a) (Y e) ≤ 7*assigned T (assignedLength F₀ x₀ y₀) i e :=
    (dist_eq_norm ..).trans_le (v₀.near e m₀ i a)
  exact used (v₀.outer e m₀ i) (v false) (v true)

include d₀

theorem initial_eq (m₀ : e ∈ E) :
    initial T (assignedLength F₀ x₀ y₀) e = initial T (Tilted.scale S) e :=
  (short d₀ (used (v₀.core e m₀) (v₀.base e m₀) (v₀.other e m₀))).1

theorem actual (m₀ : e ∈ E) (i) :
    assigned T (assignedLength F₀ x₀ y₀) i e = assigned T (Tilted.scale S) i e ∧
    assigned T (Tilted.scale S) i e = ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 :=
  short d₀ (active v₀ m₀ i)

end
end Voronoi.PressureJump
