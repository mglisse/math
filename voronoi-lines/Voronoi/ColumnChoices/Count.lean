import Voronoi.ColumnChoices.Loss

/-!
# The cost of one earlier reference per edge
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

theorem price (p : Complete E P) (many : 2*m < n)
    (d : ∀ F ⊆ E, ∀ U, m < U.card →
      (∀ e ∈ F, Has E P U e) → Thin Prod.fst Prod.snd F r) :
    Thin Prod.fst Prod.snd E (2^n*r+1) := by
  have g := (grouped d).trans (Nat.mul_le_mul_left _
    (mass_mono Prod.fst Prod.snd (filter_subset _ E)))
  have l := (loss p many).trans (show (E.image Prod.snd).card ≤ mass E Prod.fst Prod.snd from
    Nat.le_add_left ..)
  unfold Thin
  rw [add_mul,one_mul]
  exact (card_filter_add_card_filter_not (s:=E) (Found E P m)).symm.le.trans (Nat.add_le_add g l)

theorem at_times (g : ∀ e ∈ F, Has E P U e) (l : m < U.card) :
    ∃ t : Fin (m+1) ↪o Fin n, ∀ e ∈ F, ∃ f ∈ E, f.2 = e.2 ∧ f.1 ≠ e.1 ∧ ∀ i, P (t i) f e := by
  obtain ⟨t,a⟩ := WalkSteps.choose_times l
  refine ⟨t,?_⟩
  intro e m
  obtain ⟨f,p,b,c,d⟩ := g e m
  exact ⟨f,p,b,c,fun i => d _ (a i)⟩

end
end Voronoi.ColumnChoices
