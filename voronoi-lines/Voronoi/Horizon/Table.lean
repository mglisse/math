import Voronoi.Horizon.Order
import Voronoi.Copies.Price

/-!
# Reading a table on recurring pairs
-/

namespace Voronoi.Horizon

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K a b c r R : ℝ} {D n m h : ℕ} {u v t : Fin n}
variable {w : Node f → ℕ} {x : E}
variable {α : Type} {E₀ : Finset (α × α)}
variable {r₀ : Fin n → E₀ → ι} {e : ι → α × α} {I : Finset ι}

/-- The subscript is the step. The table stores one mark for
each edge at that step. -/
structure Table (I : Finset ι) (e : ι → α × α) (E : Finset (α × α))
    (W : Fin n → α → α → ι) : Prop where
  mem : ∀ ⦃x y⦄, (x,y) ∈ E → ∀ j, W j x y ∈ I
  edge : ∀ ⦃x y⦄, (x,y) ∈ E → ∀ j, e (W j x y) = (x,y)

def edges (E : Finset (α × α)) (x y : α) := (x,y) ∈ E

theorem read [Inhabited ι]
    (mem : ∀ j x, r₀ j x ∈ I) (same : ∀ j (x : E₀), e (r₀ j x) = x.val)
    (b : Fin m → Fin n) :
    ∃ W : Fin m → α → α → ι, Table I e E₀ W ∧
      ∀ ⦃x y⦄ (t : (x,y) ∈ E₀) j, W j x y = r₀ (b j) ⟨_,t⟩ := by
  let W (j) (x y : α) := if u : (x,y) ∈ E₀ then r₀ (b j) ⟨_,u⟩ else default
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro x y t j
    rw [show W j x y = _ from dif_pos t]
    exact mem _ _
  · intro x y t j
    rw [show W j x y = _ from dif_pos t]
    exact same _ _
  exact fun _ _ h _ => dif_pos h

theorem pay [Fintype α]
    (h : Copies.Price id (fun x _ => x) (edges E₀) D) : Timeline.Cheap E₀ D :=
  h _ (fun _ m => ⟨m,rfl,rfl⟩)

theorem empty [Fintype α] (u : E₀ = ∅) (D : ℕ) : Timeline.Cheap E₀ D := by
  intro p
  simp [u]

end
end Voronoi.Horizon
