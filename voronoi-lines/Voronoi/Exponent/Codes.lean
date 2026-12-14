import Voronoi.Exponent.SweepCodes

/-!
# Recording one finite attribute per witness

The code records all b attributes for each edge. In every resulting
class we can keep a long subsequence of steps with one attribute
shared by every edge and every retained step.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α γ : Type} [DecidableEq α] {V : Finset α} {G F : α → α → Prop}
variable {q l b m : ℕ}

theorem Sparse.reorder (s : Sparse V G q l) (sub : ∀ ⦃x y⦄, F x y → either G x y) :
    Sparse V F q l := by
  obtain ⟨A,bound,cov⟩ := s
  refine ⟨A,bound,?_⟩
  intro x y g
  rcases sub g with h|h
  · exact cov _ _ h
  · obtain ⟨B,hx,hy,t,e,a⟩ := cov y x h
    exact ⟨B,hy,hx,t,e,t.1 a⟩

theorem repeated [Fintype γ] (r : Fin b → γ) (many : Fintype.card γ*m < b) :
    ∃ c, ∃ t : Fin (m+1) ↪o Fin b, ∀ k, r (t k) = c := by
  obtain ⟨c,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card r
    (many.trans_eq (Fintype.card_fin b).symm)
  obtain ⟨U,sub,eq⟩ := le_card_iff_exists_subset_card.mp h
  exact ⟨c,U.orderEmbOfFin eq,fun k =>
    (mem_filter.mp (sub (orderEmbOfFin_mem U eq k))).2⟩

theorem Sparse.steps [Fintype γ] (P : γ → Fin b → α → α → Prop)
    (many : Fintype.card γ*m < b) (cover : ∀ x y, G x y → ∀ i, ∃ c, P c i x y)
    (test : ∀ c, ∀ t : Fin (m+1) ↪o Fin b,
      Sparse V (fun x y => G x y ∧ ∀ k, P c (t k) x y) q l) :
    Sparse V G q ((Fintype.card γ)^b*l) := by
  let T (r : Fin b → γ) := fun x y => G x y ∧ ∀ i, P (r i) i x y
  refine finite T (by simp) ?_ ?_
  · intro x y g
    choose r a using cover x y g
    exact ⟨r,g,a⟩
  · intro r
    obtain ⟨c,t,same⟩ := repeated r many
    refine (test c t).mono ?_
    intro x y e
    exact ⟨e.1,fun k => same k ▸ e.2 (t k)⟩

/-- The order embedding obtained by reserving the first step. -/
def tail (t : Fin (m+1) ↪o Fin b) : Fin m ↪o Fin b :=
  OrderEmbedding.ofStrictMono (fun k : Fin m => t k.succ)
    (fun _ _ lt => t.strictMono (Fin.succ_lt_succ_iff.mpr lt))

theorem first_tail (t : Fin (m+1) ↪o Fin b) (k) : t 0 < tail t k :=
  t.strictMono (Fin.succ_pos k)

end Voronoi.Exponent.Count
