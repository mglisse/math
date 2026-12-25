import Voronoi.LocalRings.Geometry
import Voronoi.SpatialTree.Rings

/-!
# Measuring all rows from the core of one edge
-/

namespace Voronoi.NodeRings

open Finset Exponent.Count Endpoint LocalGrid SpatialTree
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}

structure Distances (V : Bool → Z → β) (O : Z → U) (X : Fin n → Z → U) (K : ℝ) : Prop where
  pos : ∀ i e, 0 < dist (X i e) (O e)
  close : ∀ a e z, V a e = V a z → ∀ i, K*dist (O e) (O z) ≤ dist (X i e) (O e)
  later : ∀ a e z, V a e = V a z → ∀ i j, i < j →
    K*dist (X i e) (O e) ≤ dist (X j z) (O z)

structure Selected [Nonempty ι] (u : ι → U) (f : Z → Name α ι)
    (R : Z → Annuli n (16*K)) (O : Z → U) (X : Fin n → Z → U) : Prop where
  core : ∀ e a, dist (O e) (u (ref (side a (f e)))) ≤ (R e).core
  rows : ∀ e i a, dist (X i e) (u (ref (side a (f e)))) ∈ Set.Icc ((R e).lo i) ((R e).hi i)

variable [Nonempty ι]

theorem Selected.length (w : Selected u f R O X) (k : 1 ≤ K) (e i) :
    dist (X i e) (O e) ∈ Set.Icc ((R e).lo i/2) (2*(R e).hi i) := by
  let y := u (ref (side false (f e)))
  have v := w.rows e i false
  have sm : 2*(R e).core ≤ (R e).lo i := by
    linarith only [(R e).near i,(R e).core_pos,mul_le_mul_of_nonneg_right k (R e).core_pos.le]
  have l := w.core e false
  exact ⟨by linarith only [l,v.1,sm,dist_triangle (X i e) (O e) y],
    by linarith only [l,v.2,sm,(R e).valid i,(R e).core_pos,dist_triangle_right (X i e) (O e) y]⟩

end
end Voronoi.NodeRings
