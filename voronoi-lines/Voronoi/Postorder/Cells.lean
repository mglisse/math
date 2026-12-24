import Voronoi.Postorder.Count
import Voronoi.Endpoint.Laminar

/-!
# A postorder on a nested family of sets
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}
variable {F : Finset (Finset α)} {p : α → ℕ} {A B C D : Finset α}

/-- The order on the leaves (`p`) may give several of them the same rank. -/
structure Tree (V : Finset α) (F : Finset (Finset α)) (p : α → ℕ) : Prop where
  sub : ∀ ⦃A⦄, A ∈ F → A.Nonempty ∧ A ⊆ V
  nest : ∀ ⦃A B⦄, A ∈ F → B ∈ F → ∀ ⦃x⦄, x ∈ A → x ∈ B → A ⊆ B ∨ B ⊆ A
  interval : ∀ ⦃A⦄, A ∈ F → ∀ ⦃x y z⦄, x ∈ A → y ∈ V → z ∈ A →
    p x ≤ p y → p y ≤ p z → y ∈ A

abbrev Time := ℕ ×ₗ ℕ

/-- Order by the last leaf and break ties in favor of smaller cells. -/
def key (p : α → ℕ) (A : Finset α) : Time := toLex (A.sup p,A.card)

theorem key_mono (e : key p A ≤ key p B) : A.sup p ≤ B.sup p := by
  rcases Prod.Lex.toLex_le_toLex.mp e with l|⟨l,_⟩
  · exact le_of_lt l
  · exact le_of_eq l

theorem key_lt (p : α → ℕ) (s : A ⊂ B) : key p A < key p B := by
  have l : A.sup p ≤ B.sup p := sup_mono s.1
  rcases l.lt_or_eq with u|u
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl u)
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨u,card_lt_card s⟩)

theorem Tree.size [LinearOrder α] (g : Tree V F p) : F.card ≤ 2*V.card := by
  rcases V.eq_empty_or_nonempty with h|h
  · have no : F = ∅ := by
      by_contra! w
      obtain ⟨A,m⟩ := w
      exact ((g.sub m).1.mono (g.sub m).2).ne_empty h
    simp [no]
  have nest (A) (m : A ∈ F) (B) (n : B ∈ F) (s : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
    obtain ⟨x,hx⟩ := s
    exact g.nest m n (mem_inter.mp hx).1 (mem_inter.mp hx).2
  exact Nat.le_of_succ_le (Endpoint.nested_count h (fun _ m => g.sub m) nest)

theorem Tree.grow (g : Tree V F p) (a : A ∈ F) (b : B ∈ F)
    (m : x ∈ A) (n : x ∈ B) (e : key p A ≤ key p B) : A ⊆ B := by
  rcases g.nest a b m n with s|s
  · exact s
  exact fun _ h => by
    by_contra ne
    exact e.not_gt (key_lt p ((ssubset_iff_of_subset s).mpr ⟨_,h,ne⟩))

theorem Tree.between (g : Tree V F p) (a : A ∈ F) (b : B ∈ F) (c : C ∈ F)
    (sub : A ⊆ C) (l : key p A ≤ key p B) (u : key p B ≤ key p C) : B ⊆ C := by
  obtain ⟨x,m,e⟩ := exists_mem_eq_sup A (g.sub a).1 p
  obtain ⟨y,n,f⟩ := exists_mem_eq_sup B (g.sub b).1 p
  obtain ⟨z,o,d⟩ := exists_mem_eq_sup C (g.sub c).1 p
  have t := g.interval c (sub m) ((g.sub b).2 n) o
    (e.symm.trans_le ((key_mono l).trans_eq f)) (f.symm.trans_le ((key_mono u).trans_eq d))
  exact g.grow b c n t u

theorem Tree.inj (g : Tree V F p) : Set.InjOn (key p) (↑F : Set (Finset α)) := by
  intro A a B b e
  exact Subset.antisymm (g.between b a b Subset.rfl e.ge e.le)
    (g.between a b a Subset.rfl e.le e.ge)

end
end Voronoi.Postorder
