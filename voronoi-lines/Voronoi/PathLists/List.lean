import Voronoi.PathLists.Select

/-!
# Restricting to at most twice as many cells as visits
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

theorem list [LinearOrder ν] [Nonempty ν] (cl : Clock I (w ∘ q) t)
    (tr : Traversal w) (r : ι → Node f) :
    ∃ (T : Finset (Node f)), T.Nonempty ∧ T.card ≤ I.card*2 ∧
      ∃ (v : ν → ↥T), StrictMono ((w ∘ Subtype.val) ∘ v) ∧
        (∀ i ∈ I, (v (t i)).val = q i) ∧ ∀ i ∈ I, ∃ d : ↥T, d.val = r i := by
  obtain ⟨s,m,b,y⟩ := cl.read
  let T := I.image q ∪ I.image r
  let v : ν → ↥T := fun i => ⟨q (s i),mem_union_left _ (mem_image_of_mem q (m i))⟩
  refine ⟨T,⟨_,(v (Classical.arbitrary ν)).property⟩,?_,v,y,?_,?_⟩
  · rw [mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  · intro i h
    apply PathGrid.injective tr
    exact (cl.eq (m (t i)) h).mp (b _)
  exact fun _ h => ⟨⟨_,mem_union_right _ (mem_image_of_mem r h)⟩,rfl⟩

end
end Voronoi.PathLists
