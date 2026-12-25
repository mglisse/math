import Voronoi.ColumnChoices.Either

/-!
# At most one edge in a column has no earlier neighbor on half the steps
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

theorem loss (p : Complete E P) (many : 2*m < n) :
    (E.filter fun e => ¬ Found E P m e).card ≤ (E.image Prod.snd).card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ u => mem_image_of_mem _ (mem_filter.mp u).1
  intro e a f b eq
  obtain ⟨u,v⟩ := mem_filter.mp a
  obtain ⟨w,z⟩ := mem_filter.mp b
  exact by_contra fun ne => (one p many u w eq ne).elim v z

def group (E : Finset (β × β)) (P : Fin n → (β × β) → (β × β) → Prop)
    (m : ℕ) (U : Finset (Fin n)) := E.filter fun e => m < U.card ∧ Has E P U e

theorem grouped (d : ∀ F ⊆ E, ∀ U, m < U.card →
    (∀ e ∈ F, Has E P U e) → Thin Prod.fst Prod.snd F r) :
    Thin Prod.fst Prod.snd (E.filter (Found E P m)) (2^n*r) := by
  have count : (univ : Finset (Finset (Fin n))).card = 2^n := by simp
  rw [← count]
  refine Thin.cover (group E P m) ?_ ?_ ?_
  · intro U _ e h
    obtain ⟨a,b,c⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,U,b,c⟩
  · intro e h
    obtain ⟨a,U,b,c⟩ := mem_filter.mp h
    exact ⟨U,mem_univ _,mem_filter.mpr ⟨a,b,c⟩⟩
  intro U _
  rcases (group E P m U).eq_empty_or_nonempty with h|⟨e,h⟩
  · simp [Thin,h]
  exact d _ (filter_subset _ _) U (mem_filter.mp h).2.1 (fun _ z => (mem_filter.mp z).2.2)

end
end Voronoi.ColumnChoices
