import Voronoi.Overlay.Compose

/-!
# Independent choices of the second coordinate on each fiber
-/

namespace Voronoi.Overlay

open Finset Exponent Exponent.Count Timeline
open scoped Classical
noncomputable section

variable {α β E F : Type} [Fintype α] [LinearOrder α]
variable {M N : Finset (Finset α)} {H : Finset (α × α)}
variable {i j : Finset α} {e : α × α} {m n b c d L C q : ℕ} {K R J a : ℝ}
variable {u : Finset α → E} {v : Finset α → F}

/-- The key separates marks with distinct values of the specified attribute.
For line samples the attribute will be the dyadic band of the radius. -/
def Realizes (M : Finset (Finset α)) (r : Finset α → β) (E : Type) [MetricSpace E]
    (b : ℕ) (K : ℝ) (C : ℕ) :=
  ∃ u : Finset α → E, Test M u b K C ∧ ∀ i ∈ M, ∀ j ∈ M, u i = u j → r i = r j

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F] [Nonempty F]
variable {r : Finset α → β}

/-- No common origin or common scale is required across fibers. -/
theorem Test.refine (p : Test M u c K C) (k : 2 ≤ K)
    (q : ∀ i ∈ M, Realizes (fiber M u i) r F b K L) :
    Realizes M r (E × F) (b+1+c) K (max C L) := by
  have t (x : E) (m : x ∈ M.image u) :
      Realizes (M.filter fun j => u j = x) r F b K L := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact q i h
  unfold Realizes at t
  choose! v a h using t
  let z := fun i => v (u i) i
  have same (i) (j) (m : j ∈ fiber M u i) : z j = v (u i) j := by
    unfold z
    rw [(mem_filter.mp m).2]
  have ok (i) (m : i ∈ M) : Test (fiber M u i) z b K L := by
    apply (a (u i) (mem_image_of_mem _ m)).isometry
    intro j n l d
    rw [same i j n,same i l d]
  obtain ⟨w,y,g⟩ := p.compose k ok
  refine ⟨w,y,fun i m j n f => ?_⟩
  obtain ⟨d,x⟩ := g i j f
  have s : j ∈ fiber M u i := mem_filter.mpr ⟨n,d.symm⟩
  exact h _ (mem_image_of_mem _ m) i (mem_filter.mpr ⟨m,rfl⟩) j s (x.trans (same i j s))

end
end Voronoi.Overlay
