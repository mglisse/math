import Voronoi.Axial.Graph

/-!
# The graph of transverse angular repetitions has linear size
-/

namespace Voronoi.Axial

open Exponent AngularCount
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}

open Finset

variable {G : ι → ι → Prop}

/-- Count directed edges. For an undirected graph each edge is counted twice. -/
theorem Graph.edges (H₀ : Graph V G L f l₀ z₀ δ)
    (T : Settings F δ) (I : Windows F l₀ z₀) (many : need F.count ≤ n)
    (ends : E ⊆ V ×ˢ V) (sub : ∀ e ∈ E, G e.1 e.2) : E.card ≤ 12 * V.card := by
  apply edge_count (I.affine f L) _ _ many ends
  · intro t a b c d ab cb cd ac bd le
    exact (H₀.sub t).exclude T (I.sub t) le_rfl (mem_product.mp (ends ab)).1
      (mem_product.mp (ends ab)).2 (mem_product.mp (ends cd)).1 (mem_product.mp (ends cd)).2
      (sub _ ab) (sub _ cb) (sub _ cd) ac bd le
  · intro t a b c d ab cb cd ac bd le
    apply (H₀.sub t).exclude T (I.sub t) le_rfl (mem_product.mp (ends cd)).2
      (mem_product.mp (ends cd)).1 (mem_product.mp (ends ab)).2 (mem_product.mp (ends ab)).1
      (H₀.symm (sub _ cd)) (H₀.symm (sub _ cb)) (H₀.symm (sub _ ab)) bd.symm ac.symm
    intro k
    exact ⟨neg_le_neg_iff.mp (le k).2.2,neg_le_neg_iff.mp (le k).2.1,neg_le_neg_iff.mp (le k).1⟩

theorem Graph.count (H₀ : Graph V G L f l₀ z₀ δ) (T : Settings F δ)
    (I : Windows F l₀ z₀) (many : need F.count ≤ n) :
    ((V ×ˢ V).filter fun e => G e.1 e.2).card ≤ 12 * V.card :=
  H₀.edges T I many (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

end
end Voronoi.Axial
