import Voronoi.Orders.Basic

/-!
# Concatenating the chosen orders inside groups
-/

namespace Voronoi.Orders

open Finset Timeline Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]
variable [LinearOrder κ] {M N : Finset (Finset α)} {A B : α × α → Finset ι}
variable {P : α → Finset ι} {E : Finset (α × α)} {T : Finset ι}
variable {r g : Finset α → ℕ} {φ : Finset α → ι} {z : Finset α → κ}
variable {b c X Y Z D m n k a : ℕ}

def piece (M : Finset (Finset α)) (z : Finset α → κ) (j : κ) :=
  M.filter (z · = j)

variable {v : κ → Finset α → ℕ} {j : κ}

omit [Fintype α] [LinearOrder α] in
theorem piece_sub (z : Finset α → κ) (j : κ) (s : N ⊆ M) :
    piece N z j ⊆ piece M z j :=
  filter_subset_filter _ s

def code (z : Finset α → κ) (v : κ → Finset α → ℕ) (i : Finset α) : κ ×ₗ ℕ :=
  toLex (z i, v (z i) i)

def together (M : Finset (Finset α)) (z : Finset α → κ) (v : κ → Finset α → ℕ)
    (i : Finset α) := Timeline.index (M.image (code z v)) (code z v i)

theorem injective (a : ∀ j ∈ M.image z, Suitable (piece M z j) (v j) X) :
    Set.InjOn (together M z v) (↑M : Set (Finset α)) := by
  intro i hi k hk h
  have eq : code z v i = code z v k := (index_strict (M.image (code z v))).injOn
    (mem_image_of_mem _ hi) (mem_image_of_mem _ hk) h
  have w := congrArg ofLex eq
  have f : z i = z k := congrArg Prod.fst w
  have g : v (z i) i = v (z k) k := congrArg Prod.snd w
  rw [← f] at g
  exact (a _ (mem_image_of_mem _ hi)).1 (mem_filter.mpr ⟨hi,rfl⟩) (mem_filter.mpr ⟨hk,f.symm⟩) g

section
omit [Fintype α] [LinearOrder α] [Fintype ι]

theorem earlier (s : N ⊆ M) (o : Respects N (together M z v) φ)
    {i k : Finset α} (hi : i ∈ N) (hk : k ∈ N) (h : z i < z k) :
    φ i < φ k := o _ hi _ hk (index_strict (M.image (code z v))
      (mem_image_of_mem _ (s hi)) (mem_image_of_mem _ (s hk))
      (Prod.Lex.toLex_lt_toLex.mpr (.inl h)))

theorem within_piece (s : N ⊆ M) (o : Respects N (together M z v) φ) (j : κ) :
    Respects (piece N z j) (v j) φ := by
  intro i hi k hk h
  obtain ⟨x,xi⟩ := mem_filter.mp hi
  obtain ⟨y,yk⟩ := mem_filter.mp hk
  apply o i x k y
  apply index_strict (M.image (code z v)) (mem_image_of_mem _ (s x)) (mem_image_of_mem _ (s y))
  unfold code
  rw [xi,yk]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩)

end

end
end Voronoi.Orders
