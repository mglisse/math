import Voronoi.TopPicks.Choose

/-!
# Simultaneous selection with a separate center on each edge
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

variable [Nonempty ι] [LinearOrder ι] [Fintype Z] {v : ι → Node p}
variable {F : α × α → Node p → Node p → Prop} {t : α × α → ι → Node p}

theorem select (pk : Packing (E × ℝ) 32 D) (size : length D m ≤ n)
    (k : 1 < K) (copies : CopiesAt f V L) (seq : LocalRings.Ordered V R)
    (w : ∀ e, Witnessed (fun _ => v) A (R e) (f e)) (s : PathGrid.Located v A t F) :
    ∃ O U : Z → Node p, ∃ X P : Fin m → Z → Node p, Retained V O X P K ∧
      (∀ e, F (labels (f e)) (U e) (O e)) ∧ ∀ i e, F (labels (f e)) (P i e) (X i e) := by
  obtain ⟨O,U,X,P,a,d,x,z⟩ := choose k copies seq w s
  obtain ⟨r,h⟩ := reduce pk size (zero_le_one.trans k.le) a d
  exact ⟨_,_,_,_,h,x,fun i e => z (r i e) e⟩


end
end Voronoi.TopPicks
