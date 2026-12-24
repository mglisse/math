import Voronoi.Departure.Price
import Voronoi.Log.Sparsity

/-!
# A sparse cover for a graph on assigned points
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

open Filter
open scoped Topology

open Exponent.Count Log.Cut.Overlap

theorem Across.sub {W : Finset ι} (o : Across V L Z N a b ε x y) (s : W ⊆ V) :
    Across W L Z N a b ε x y := by
  obtain ⟨X,Q,t,r⟩ := o
  exact ⟨X,Q,⟨t.height,t.pos,t.cap,t.small,t.anchor,t.tie,
    fun _ m => t.strict _ (s m)⟩,r⟩

theorem Net.thin [Fintype ι] [LinearOrder ι] {left : ι → Prop}
    (A : Net C) {l₀ z₀ : Fin A.steps → ℝ}
    (ge : ∀ e ∈ E, G e.1 e.2) (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j)
    (D : Arbitrary.Distinct L) (size : V.card ≤ n)
    (ends : ∀ ⦃a b⦄, G a b → a ∈ V ∧ b ∈ V)
    (lr : ∀ ⦃a b⦄, G a b → left a ∧ ¬left b)
    (obs : ∀ ⦃a b⦄, G a b → ∀ k, Across V L Z N a b (C.ε/2) (l₀ k) (z₀ k)) :
    Thin Prod.fst Prod.snd E (A.cost n) := by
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
  refine (A.arbitrary unit pos valid gap D ((card_le_card sub).trans size) use ne
    (fun _ m k => (obs (ge _ m) k).sub sub)).trans
      (Nat.mul_le_mul_left _ ?_)
  unfold mass
  convert card_union_le (E.image Prod.fst) (E.image Prod.snd) using 1
  congr! 3

theorem Net.sparse [Fintype ι] [LinearOrder ι] {left : ι → Prop}
    (A : Net C) {l₀ z₀ : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₀ k) (valid : ∀ k, l₀ k ≤ z₀ k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*z₀ k ≤ l₀ j)
    (D : Arbitrary.Distinct L) (size : V.card ≤ n)
    (ends : ∀ ⦃a b⦄, G a b → a ∈ V ∧ b ∈ V)
    (lr : ∀ ⦃a b⦄, G a b → left a ∧ ¬left b)
    (obs : ∀ ⦃a b⦄, G a b → ∀ k, Across V L Z N a b (C.ε/2) (l₀ k) (z₀ k)) :
    Sparse univ G q (4*(A.cost n)) := by
  let U := univ.filter (fun e : ι × ι => G e.1 e.2)
  have bound : ∀ E ⊆ U, Thin Prod.fst Prod.snd E (A.cost n) :=
    fun _ s => A.thin (fun _ h => (mem_filter.mp (s h)).2) unit pos valid gap D size ends lr obs
  rw [show 4*(A.cost n) = 2*(A.cost n) + 2*(A.cost n) by omega]
  exact (peel bound).sparse lr fun x y g =>
    ⟨(x,y),mem_filter.mpr ⟨mem_univ _,g⟩,rfl,rfl⟩

end
end Voronoi.Departure
