import Voronoi.Branches.Lowest

/-!
# A stored point on the path or a direction available along the whole path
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

/-- Include all children of the lowest common ancestors, so that a
newly available direction can be read from its first usable branch. -/
theorem junctions (τ : Tree γ F) (A : Finset γ) :
    ∃ B : Finset γ, B.card ≤ A.card * (2*(F+1)) ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ r s, r ≤ s → ∀ {w v : γ → δ}, Walks w v →
        w a ≤ w s → v b ≤ v s →
        (∃ d ∈ B, r ≤ d ∧ d ≤ s) ∨
        (∃ c ∈ B, c ≤ r ∧ (w a < w c ∨ v b < v c)) := by
  choose T size first using τ.children
  let B := (forks A).biUnion fun d => insert d (T d)
  have pick (d) (m : d ∈ forks A) : insert d (T d) ⊆ B :=
    fun _ e => mem_biUnion.mpr ⟨d,m,e⟩
  refine ⟨B,?_,?_⟩
  · have l : B.card ≤ (forks A).card * (F+1) :=
      Storage.union_card_le _ _ fun d _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right (size d) _)
    exact l.trans ((Nat.mul_le_mul_right _ (forks_size τ A)).trans_eq (by ring))
  intro a ma b mb r s h w v o x y
  obtain ⟨d,l⟩ := τ.lowest a b
  have f : d ∈ forks A := mem_filter.mpr ⟨mem_univ _,a,ma,b,mb,l⟩
  have ds := o.reaches l x y
  by_cases z : r ≤ d
  · exact .inl ⟨d,pick _ f (mem_insert_self _ _),z,ds⟩
  have dr := lt_of_le_not_ge ((τ.chain ds h).resolve_right z) z
  obtain ⟨c,m,dc,cr⟩ := first _ _ dr
  refine .inr ⟨c,pick _ f (mem_insert_of_mem m),cr,?_⟩
  by_cases ca : c ≤ a
  · have cb : ¬ c ≤ b := fun e => dc.not_ge (l.2.2 _ ca e)
    exact .inr (o.right.before (cr.trans h) y cb)
  exact .inl (o.left.before (cr.trans h) x ca)

end
end Voronoi.Branches
