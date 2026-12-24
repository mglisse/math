import Voronoi.Axial.Frames
import Voronoi.Log.Sparsity

/-!
# A sparse cover from the moving-origin test
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}
variable {p : Parameters}

open Finset Exponent.Count Log.Cut.Overlap

theorem InStep.sub {W : Finset ι} (o : InStep V L N a b ε x y) (s : W ⊆ V) :
    InStep W L N a b ε x y := by
  obtain ⟨X,Q,t,r⟩ := o
  exact ⟨X,Q,⟨t.height,t.pos,t.cap,t.small,fun _ m => t.near _ (s m),t.tie,
    fun _ m => t.strict _ (s m)⟩,r⟩

theorem Mesh.thin {left : ι → Prop}
    (C : Mesh p) {l₀ z₀ : Fin C.steps → ℝ}
    (ge : ∀ e ∈ E, G e.1 e.2) (unit : ‖N‖ = 1) (I : Intervals p l₀ z₀) (D : Directions V L)
    (ends : ∀ ⦃a b⦄, G a b → a ∈ V ∧ b ∈ V)
    (lr : ∀ ⦃a b⦄, G a b → left a ∧ ¬left b)
    (obs : ∀ ⦃a b⦄, G a b → ∀ k, InStep V L N a b p.ε (l₀ k) (z₀ k)) :
    Thin Prod.fst Prod.snd E C.cost := by
  let W := E.image Prod.fst ∪ E.image Prod.snd
  have sub : W ⊆ V := by
    intro i m
    rcases mem_union.mp m with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (ends (ge _ he)).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (ends (ge _ he)).2
  have ne (e) (m : e ∈ E) : e.1 ≠ e.2 :=
    fun h => (lr (ge _ m)).2 (h ▸ (lr (ge _ m)).1)
  have use : E ⊆ W ×ˢ W := fun _ m =>
    mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ m),
      mem_union_right _ (mem_image_of_mem _ m)⟩
  exact (C.count unit I (fun _ _ h m => D (sub h) (sub m)) use ne
    (fun _ m k => (obs (ge _ m) k).sub sub)).trans
      (Nat.mul_le_mul_left _ (card_union_le (E.image Prod.fst) (E.image Prod.snd)))

theorem Mesh.sparse [Fintype ι] [DecidableEq ι] {q : ℕ} {left : ι → Prop}
    (C : Mesh p) {l₀ z₀ : Fin C.steps → ℝ}
    (unit : ‖N‖ = 1) (I : Intervals p l₀ z₀) (D : Directions V L)
    (ends : ∀ ⦃a b⦄, G a b → a ∈ V ∧ b ∈ V)
    (lr : ∀ ⦃a b⦄, G a b → left a ∧ ¬left b)
    (obs : ∀ ⦃a b⦄, G a b → ∀ k, InStep V L N a b p.ε (l₀ k) (z₀ k)) :
    Sparse univ G q (4*C.cost) := by
  let U := univ.filter (fun e : ι × ι => G e.1 e.2)
  have bound : ∀ E ⊆ U, Thin Prod.fst Prod.snd E C.cost :=
    fun _ s => C.thin (fun _ h => (mem_filter.mp (s h)).2) unit I D ends lr obs
  rw [show 4*C.cost = 2*C.cost + 2*C.cost by omega]
  exact (peel bound).sparse lr fun x y g =>
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,g⟩,rfl,rfl⟩

end
end Voronoi.Axial
