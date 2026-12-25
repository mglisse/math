import Voronoi.SpotBands.Few

/-!
# Selecting an entire contact set by testing one point per interval
-/

namespace Voronoi.SpotBands

open Finset Exponent Exponent.Spatial Exponent.Count Anchors Orders.Space
open scoped Classical
noncomputable section

variable {E α ι : Type} [MetricSpace E] {S : Finset E}
variable {f : Anchors.Grid S} {x y z : E} {t s D b C h m : ℕ}
variable {w : E → ℕ} {u : ι → E} {flags : ℕ → E → Bool}
variable {G : ℝ} {A : α × α → Finset ι} {U : Finset (α × α)}
variable {a : s < 4} {r R : ℝ} {T : Finset ι} {V : ι → Finset E}

variable [LinearOrder ι]

theorem shell (z : Compatible (Spots.parts f a flags) 0 w)
    (pk : Packing E (16^4+2) D) (p : 0 < r) (q : 0 < R) (y : E)
    (v : Intervals S w T V) (big : 12*D < T.card)
    (each : ∀ i ∈ T, ∃ x ∈ V i, r ≤ dist x y ∧ dist x y ≤ R) :
    ∃ i ∈ T, ∀ x ∈ V i, r ≤ 8*dist x y ∧ dist x y ≤ 5*R := by
  let A := T.filter (Cross V y (r/8))
  let B := T.filter (Cross V y R)
  have f₁ : A.card ≤ 6*D := few z pk (by positivity) y v
  have f₂ : B.card ≤ 6*D := few z pk q y v
  have g : ¬T ⊆ A ∪ B := by
    intro l
    have := (card_le_card l).trans (card_union_le A B)
    omega
  obtain ⟨i,m,h⟩ := not_subset.mp g
  obtain ⟨u,n,a,b⟩ := each i m
  refine ⟨i,m,fun x k => ⟨?_,?_⟩⟩
  · by_contra! deny
    exact h (mem_union_left _ (mem_filter.mpr ⟨m,⟨x,k,by linarith⟩,u,n,by linarith⟩))
  by_contra! deny
  exact h (mem_union_right _ (mem_filter.mpr ⟨m,⟨u,n,b⟩,x,k,deny⟩))

end
end Voronoi.SpotBands
