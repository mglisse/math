import Voronoi.RowMarks.List

/-!
# Choosing the lists independently in all rows
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

variable {v : α → β} {x : β} {F : β → Finset α}

def here (E : Finset α) (v : α → β) (x : β) := E.filter (fun e => v e = x)

structure Marks (E : Finset α) (v : α → β) (p : α → ℝ)
    (l r : β → ℝ) (F : β → Finset α) : Prop where
  sub : ∀ x, F x ⊆ here E v x
  count : ∀ x, (here E v x).card ≤ 4 + 2*(F x).card
  test : ∀ x, ∀ e ∈ F x, ∃ W ⊆ here E v x, W.card ≤ 5 ∧ Gap p (l x) (r x) (F x) e W

def Independent (E : Finset α) (v : α → β) (p : α → ℝ) :=
  ∀ ⦃e f⦄, e ∈ E → f ∈ E → v e = v f → p e = p f → e = f

theorem marks (g : Independent E v p) : ∃ l r F, Marks E v p l r F := by
  have inj (x : β) : Set.InjOn p (here E v x) := by
    intro e m f n t
    obtain ⟨a,b⟩ := mem_filter.mp (show e ∈ here E v x from m)
    obtain ⟨c,d⟩ := mem_filter.mp (show f ∈ here E v x from n)
    exact g a c (b.trans d.symm) t
  choose l r F sub count test using fun x => choose_marks _ _ (inj x)
  exact ⟨l,r,F,sub,count,test⟩

def kept (E : Finset α) (v : α → β) (F : β → Finset α) :=
  E.filter fun e => e ∈ F (v e)

theorem kept_sub : kept E v F ⊆ E := filter_subset ..

end
end Voronoi.RowMarks
