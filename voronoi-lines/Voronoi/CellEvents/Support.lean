import Voronoi.CellEvents.Times

/-!
# Applying a local occurrence bound to a list of times
-/

namespace Voronoi.CellEvents

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches Timeline
open scoped Classical
noncomputable section

variable {E α : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] {w : Node f → ℕ} {U : Finset (α × α)}
variable {T A B : Finset ℕ} {I : α × α → Finset ℕ} {P : α → Finset ℕ}
variable {F : α × α → Node f → Node f → Prop}
variable {C D K L n m h b : ℕ} {R : ℝ}

theorem apply_budget (z : Rounding.Budget (times T ∘ I) n K)
    (s : Inside U I T) (v : Valid P T) (c : Charged univ I P) :
    mass U I ≤ n + K * weight P := by
  have x : mass U I = mass U (times T ∘ I) := by
    refine sum_congr rfl fun e m => ?_
    exact (card (s _ m)).symm
  have y : weight (times T ∘ P) = weight P :=
    sum_congr rfl fun e _ => card (v e)
  have h := z (fun _ => Subset.rfl) (charged c v)
  rw [y] at h
  rw [x]
  exact le_trans (sum_le_sum_of_subset (subset_univ _)) h

omit [Fintype α] in
theorem support (z : ∀ e, (I e).Nonempty → e ∈ U) :
    ∀ e, ((times T ∘ I) e).Nonempty → e ∈ U := by
  rintro e ⟨i,p⟩
  exact z e ⟨i.val,mem.mp p⟩

end
end Voronoi.CellEvents
