import Voronoi.AngularCount.Early
import Voronoi.AngularCount.Density
import Voronoi.Exponent.Blocks

/-!
# One rank order for the charges and ties at the median
-/

namespace Voronoi.AngularCount

open Finset Exponent Exponent.Count Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β : Type} {m n h k q l : ℕ} {a b c d t x y z : α} {E : Finset (α × α)}
variable {r : α → ℕ} {w : α → α → ℝ} {p u : α → ℝ} {s v J : ℝ}
variable {F : α → α → Prop} {left : α → Prop}

variable [Fintype α]

def key (left : α → Prop) (X : α → ℝ) (x : α) : ℝ ×ₗ (Bool ×ₗ Fin (Fintype.card α)) :=
  toLex (X x,toLex (decide (¬left x),Fintype.equivFin α x))

theorem order (left : α → Prop) (X : α → ℝ) :
    ∃ r : α → ℕ, Function.Injective r ∧
      (∀ ⦃x y⦄, left x → ¬left y → X x ≤ X y → r x < r y) ∧
      (∀ ⦃x y⦄, r x < r y → X x ≤ X y) := by
  let k := key left X
  let S := univ.image k
  have v (x) : k x ∈ S := mem_image_of_mem _ (mem_univ _)
  let r x := Ordered.rank S (k x)
  have f (x y) : r x < r y ↔ k x < k y := Ordered.rank_order (v x) (v y)
  refine ⟨r,?_,?_,?_⟩
  · intro x y g
    have e : key left X x = key left X y := Ordered.rank_inj (v x) (v y) g
    exact (Fintype.equivFin α).injective
      (congrArg (fun z => (ofLex (ofLex z).2).2) e)
  · intro x y a b u
    apply (f x y).mpr
    rcases u.eq_or_lt with e|e
    · apply Prod.Lex.toLex_lt_toLex.mpr
      refine .inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
      simp [a,b]
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl e)
  · intro x y a
    exact le_of_not_gt fun t => a.not_ge ((f y x).mpr
      (Prod.Lex.toLex_lt_toLex.mpr (.inl t))).le

end
end Voronoi.AngularCount
