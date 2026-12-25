import Voronoi.NamedGrid.Witnessed

/-!
# Pair uniqueness and distance comparability on names
-/

namespace Voronoi.NamedGrid

open Finset Exponent Exponent.Count Endpoint LocalGrid
open scoped Classical
noncomputable section

variable {α β κ ι Z : Type}
variable {π₀ : κ → α} {v : α → α → κ}
variable {z y : Name κ ι} {a : Bool} {E : Finset (Name κ ι)}
variable {f : Z → Name κ ι} {V : Bool → Z → β} {L b : ℕ}
variable {Y : Type} [MetricSpace Y] {p : α → ι → Y} {A : α × α → Finset ι}
variable {A₀ : κ × κ → Finset ι} {K G : ℝ} {R : Annuli b G}

omit [MetricSpace Y] in
theorem Domain.unique (d : Domain π₀ v A₀ A) (u : PairUnique p A) :
    PairUnique (p ∘ π₀) A₀ := by
  intro e i j a b t eq
  apply u (d.le _ a) (d.le _ b) t
  cases t <;> exact eq

theorem Domain.comparable (d : Domain π₀ v A₀ A) (u : Endpoint.Comparable p A K) :
    Endpoint.Comparable (p ∘ π₀) A₀ K := by
  intro x y i j a b
  exact u (π₀ x) (π₀ y) i j (a.imp (fun t => d.le _ t) (fun t => d.le _ t))
    (b.imp (fun t => d.le _ t) (fun t => d.le _ t))

end
end Voronoi.NamedGrid
