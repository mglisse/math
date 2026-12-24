import Voronoi.Lending.Reserve

/-!
# Reusing the same colors in all radius bands
-/

namespace Voronoi.Lending

open Finset Exponent Exponent.Count Exponent.Spatial Anchors Breadth
open scoped Classical
noncomputable section

variable {E ι : Type} [MetricSpace E] {A : Finset E} {M : Finset ι}
variable {f : Grid A} {d t g a : ι → ℝ} {V : ι → Finset E}
variable {x y : E} {i j : ι} {n D : ℕ} {h : ℝ}


theorem Layout.bands [Nonempty ι] (b : Layout M V d t g a h)
    (pack : Packing E 8 n) (wide : Packing E (1+6) D) (β : ι → ℤ) :
    ∃ (r : ι → ι) (c : ι → E → Hue n D),
      (∀ i ∈ M, r i ∈ M ∧ β (r i) = β i ∧ Uses V d h i (r i) ∧ (i ≠ r i → g i < g (r i))) ∧
      ∀ i ∈ M, ∀ j ∈ M, β i = β j → g (r i) < g (r j) →
        ∀ x ∈ V i, ∀ y ∈ V j, c i x = c j y → t (r i) ≤ dist x y := by
  let H := fun s => M.filter (fun i => β i = s)
  have sub (s) : H s ⊆ M := filter_subset _ _
  choose r c good high using fun s => (b.sub (sub s)).reserve pack wide
  have f (i) (m : i ∈ M) : i ∈ H (β i) := mem_filter.mpr ⟨m,rfl⟩
  refine ⟨fun i => r (β i) i,fun i => c (β i) i,?_,?_⟩
  · intro i m
    obtain ⟨a,b⟩ := good _ _ (f _ m)
    exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,b⟩
  intro i m j v t
  simp only [← t]
  exact high _ _ (f _ m) _ (mem_filter.mpr ⟨v,t.symm⟩)

end
end Voronoi.Lending
