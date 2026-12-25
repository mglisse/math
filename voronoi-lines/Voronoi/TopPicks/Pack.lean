import Voronoi.NodeRings.Centers
import Voronoi.PathGrid.Count
import Voronoi.EscapeRows.Windows

/-!
# A bound for disjoint paths that reach a common level
-/

namespace Voronoi.TopPicks

open Finset Exponent Exponent.Count Exponent.Spatial Endpoint LocalGrid SpatialTree NodeRings
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : Levels S}
variable {D m b : ℕ} {O₀ : Z → Node p} {X₀ P : Fin n → Z → Node p}

variable {q t : Fin b → Node p} {y : Node p}

/-- If all paths reach level k, their cells at that level are distinct.
So at most 2D disjoint paths can end within distance scale(k) of y. -/
theorem pack (pk : Packing (E × ℝ) 32 D) (k : ℕ) (low : ∀ i, t i ≤ q i)
    (apart : ∀ i j c, t i ≤ c → c ≤ q i → t j ≤ c → c ≤ q j → i = j)
    (top : ∀ i, k ≤ (t i).height) (near : ∀ i, dist (q i) y ≤ p.scale k) :
    b ≤ D*2 := by
  let a (i) := Node.up k (q i)
  have lower (i) : a i ≤ q i := Node.up_le _ _
  have upper (i) : t i ≤ a i :=
    Node.compare (low i) (lower i) (max_le (Node.higher (low i)) ((min_le_left _ _).trans (top i)))
  have inj : Function.Injective a := by
    intro i j h
    exact apart i j _ (upper i) (lower i) ((upper j).trans_eq h.symm) (h.le.trans (lower j))
  have s : Anchors.Separate (univ.image a) (p.scale k) := by
    intro x h z l
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    exact Node.up_apart
  have r : ∀ x ∈ univ.image a, dist x y ≤ 32*p.scale k := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (dist_triangle _ (q i) _).trans
      ((add_le_add (Node.up_near k _) (near i)).trans (by linarith only [p.pos k]))
  have h := s.local_count (Node.packing pk) (p.pos _) y Subset.rfl r
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at h

end
end Voronoi.TopPicks
