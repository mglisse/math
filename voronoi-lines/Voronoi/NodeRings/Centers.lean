import Voronoi.NodeRings.Scale

/-!
# The comparisons between centers needed for the graph test
-/

namespace Voronoi.NodeRings

open Finset Exponent.Count Endpoint LocalGrid SpatialTree
open scoped Classical
noncomputable section

variable {Z α β ι U : Type} [MetricSpace U] {V : Bool → Z → β} {e z : Z}
variable {K C : ℝ} {a : Bool} {n L : ℕ} {i j : Fin n} {u : ι → U}
variable {f : Z → Name α ι} {A : α × α → Finset ι} {R : Z → Annuli n (16*K)}
variable {O : Z → U} {X : Fin n → Z → U}

structure Steps (V : Bool → Z → β) (E : Finset Z) (Y : Z → U) (r : Fin n → Z → ℝ)
    (K : ℝ) : Prop where
  positive : ∀ e ∈ E, ∀ i, 0 < r i e
  close : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i, K*dist (Y e) (Y z) ≤ r i e
  later : ∀ a, ∀ e ∈ E, ∀ z ∈ E, V a e = V a z → ∀ i j, i < j → K*r i e ≤ r j z

variable {M : Finset U} {p : Levels M}
variable {O₀ : Z → Node p} {X₀ : Fin (n+1) → Z → Node p}

theorem Distances.steps [Fintype Z] (s : Distances V O₀ X₀ K) (pk : 0 ≤ K) :
    Steps V univ (fun e => (O₀ e).center) (rad O₀ X₀) K := by
  refine ⟨fun _ _ _ => s.pos _ _,?_,fun a e _ z _ same i j l =>
    s.later a e z same _ _ (Fin.succ_lt_succ_iff.mpr l)⟩
  intro a e m z u h i
  have v := s.close a e z h i.succ
  rw [Node.dist_nodes] at v
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) pk).trans v

end
end Voronoi.NodeRings
