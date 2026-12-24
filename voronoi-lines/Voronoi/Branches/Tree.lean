import Voronoi.Endpoint.Laminar
import Voronoi.Spans.Count

/-!
# Paths from an ancestor to a descendant and the two tree traversals
-/

namespace Voronoi.Branches

open Finset Exponent Exponent.Count Rounding
open scoped Classical
noncomputable section

variable {α ι β γ δ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ] [LinearOrder δ]
variable {p q : ι → γ} {g : ι → Finset α} {i j t u : ι}
variable {S T : Finset α} {x y : α} {e : α × α} {U V : Finset ι}
variable {a b c d r s : γ} {w v : γ → δ} {A B : Finset γ}
variable {C D F G K L M n m h k : ℕ}

/-- The order on the nodes is ancestral, with the root first. -/
structure Tree (γ : Type) [PartialOrder γ] (F : ℕ) : Prop where
  joint : ∀ a b : γ, ∃ d, d ≤ a ∧ d ≤ b
  chain : ∀ ⦃a b d : γ⦄, a ≤ d → b ≤ d → a ≤ b ∨ b ≤ a
  children : ∀ a : γ, ∃ A : Finset γ, A.card ≤ F ∧
    ∀ b : γ, a < b → ∃ d ∈ A, a < d ∧ d ≤ b

/-- All descendants are consecutive. -/
structure Traversal (w : γ → δ) : Prop where
  mono : Monotone w
  between : ∀ ⦃a b c⦄, a ≤ c → w a ≤ w b → w b ≤ w c → a ≤ b

/-- Use preorder and the reverse of postorder. On incomparable nodes
the two orders run in opposite directions. -/
structure Walks (w v : γ → δ) : Prop where
  left : Traversal w
  right : Traversal v
  common : ∀ ⦃a b⦄, w a ≤ w b → v a ≤ v b → a ≤ b

omit [Fintype γ] in
theorem Traversal.before (o : Traversal w) (l : a ≤ c) (right : w b ≤ w c)
    (miss : ¬ a ≤ b) : w b < w a :=
  lt_of_not_ge fun z => miss (o.between l z right)

def Lowest (d a b : γ) : Prop :=
  d ≤ a ∧ d ≤ b ∧ ∀ r, r ≤ a → r ≤ b → r ≤ d

theorem Tree.lowest (τ : Tree γ F) (a b : γ) : ∃ d, Lowest d a b := by
  let W := univ.filter fun d => d ≤ a ∧ d ≤ b
  obtain ⟨r,u,l⟩ := τ.joint a b
  have ne : W.Nonempty := ⟨r,mem_filter.mpr ⟨mem_univ _,u,l⟩⟩
  obtain ⟨d,h⟩ := exists_maximal ne
  obtain ⟨z,t⟩ := (mem_filter.mp h.1).2
  refine ⟨d,z,t,fun r x y => ?_⟩
  exact (τ.chain x z).elim id (h.2 (mem_filter.mpr ⟨mem_univ _,x,y⟩))

omit [Fintype γ] in
theorem Walks.reaches (o : Walks w v) (l : Lowest d a b) (x : w a ≤ w c)
    (y : v b ≤ v c) : d ≤ c :=
  o.common ((o.left.mono l.1).trans x) ((o.right.mono l.2.1).trans y)

end
end Voronoi.Branches
