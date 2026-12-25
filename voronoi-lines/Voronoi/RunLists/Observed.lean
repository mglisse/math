import Voronoi.CellLists.Cost
import Voronoi.LocalKeys.Tests
import Voronoi.LocalCosts.Words

/-!
# The observations needed to control repeated names
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

variable [LinearOrder τ]

/-- At each copy of a line all observations of a row precede the next
row. No ordering is required between disjoint pairs. -/
structure Observed (I : Finset ι) (x : ι → τ) (e : ι → α × α) (R : ι → ι → Prop)
    (X : Fin b → Z → ι) (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) : Prop where
  copies : Bounded V l E 1
  mem : ∀ i, ∀ z ∈ E, X i z ∈ I
  label : ∀ i, ∀ z ∈ E, e (X i z) = l z
  same : ∀ i j, ∀ z ∈ E, R (X i z) (X j z)
  ord : ∀ a i j, i < j → ∀ u ∈ E, ∀ v ∈ E, V a u = V a v → x (X i u) < x (X j v)

def Test (I : Finset ι) (x : ι → τ) (e : ι → α × α) (R : ι → ι → Prop) (h b D : ℕ) :=
  ∀ {Z β : Type} [Fintype Z] {V : Bool → Z → β} {l : Z → α × α} {E : Finset Z} {X : Fin b → Z → ι},
    LocalKeys.Size Z h → Observed I x e R X V l E → ThinAt V E D

end
end Voronoi.RunLists
