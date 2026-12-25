import Voronoi.NodeRings.Data

/-!
# Separation at a common vertex
-/

namespace Voronoi.NodeRings

open Finset Exponent.Count Endpoint LocalGrid SpatialTree
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}

variable [Nonempty ι] [LinearOrder ι] [Fintype Z]

theorem Selected.ordered (w : Selected u f R O X) (k : 1 ≤ K)
    (copies : CopiesAt f V L) (seq : LocalRings.Ordered V R) : Distances V O X K := by
  refine ⟨fun i e => (half_pos ((R e).lo_pos i)).trans_le (w.length k e i).1,?_,?_⟩
  · intro a e z same i
    have l := w.core e a
    rw [copies.tags a e z same] at l
    have t := (dist_triangle_right _ _ _).trans (add_le_add l (w.core z a))
    have l₀ := seq.start a e e rfl i
    have l₁ := seq.start a z e same.symm i
    linarith only [mul_le_mul_of_nonneg_left t (zero_le_one.trans k),
      l₀,l₁,(R e).lo_pos i,(w.length k e i).1]
  intro a e z same i j lt
  linarith only [seq.gaps a e z same i j lt,(w.length k z j).1,
    mul_le_mul_of_nonneg_left (w.length k e i).2 (zero_le_one.trans k),(R z).lo_pos j]

end
end Voronoi.NodeRings
