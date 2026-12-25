import Voronoi.LocalCosts.Results
import Voronoi.Recursive.Paired

/-!
# Graph tests with annuli separated at each endpoint
-/

namespace Voronoi.LocalRings

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space LocalGrid Exponent.Count
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

variable {Z β : Type} [Fintype Z] {V : Bool → Z → β} {e : Z → Name α ι}
variable {G₀ : ℝ} {Y : Z → ℕ → ℕ} {u v : Z}

/-- For incident edges the index order must give separated length ranges. -/
structure Ordered (V : Bool → Z → β) (R : Z → Annuli b G₀) : Prop where
  start : ∀ a z w, V a z = V a w → ∀ i, G₀*(R z).core ≤ (R w).lo i
  gaps : ∀ a z w, V a z = V a w → ∀ i j, i < j → G₀*(R z).hi i ≤ (R w).lo j

/-- A name and two occurrences can specify a split. -/
def slots (α ι : Type) [Fintype α] [Fintype ι] := Fintype.card (Name α ι × ι × ι)

/-- At each vertex, one label, one reference time, and bounded multiplicity
for any fixed label of the partner. -/
def Geometric (p : α → ι → E) (A : α × α → Finset ι) (L b C : ℕ) (G₀ : ℝ) :=
  ∀ (Z β : Type) [Fintype Z] (e : Z → Name α ι) (V : Bool → Z → β) (R : Z → Annuli b G₀),
    Fintype.card Z ≤ slots α ι → CopiesAt e V L → Ordered V R → (∀ z, Witnessed p A (R z) (e z)) →
    Fintype.card Z ≤ C * ((univ.image (V false)).card + (univ.image (V true)).card)

end
end Voronoi.LocalRings
