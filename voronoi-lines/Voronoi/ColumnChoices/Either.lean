import Voronoi.WalkSteps.Times

/-!
# Choosing an earlier comparison separately for each edge
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

def Complete (E : Finset (β × β)) (P : Fin n → (β × β) → (β × β) → Prop) :=
  ∀ i, ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → P i e f ∨ P i f e

def Has (E : Finset (β × β)) (P : Fin n → (β × β) → (β × β) → Prop)
    (U : Finset (Fin n)) (e : β × β) :=
  ∃ f ∈ E, f.2 = e.2 ∧ f.1 ≠ e.1 ∧ ∀ i ∈ U, P i f e

def Found (E : Finset (β × β)) (P : Fin n → (β × β) → (β × β) → Prop)
    (m : ℕ) (e : β × β) := ∃ U, m < U.card ∧ Has E P U e

theorem one (p : Complete E P) (many : 2*m < n) (a : e ∈ E) (b : f ∈ E)
    (eq : e.2 = f.2) (ne : e ≠ f) : Found E P m e ∨ Found E P m f := by
  have v : e.1 ≠ f.1 := fun r => ne (Prod.ext r eq)
  by_cases t : m < (univ.filter fun i => P i e f).card
  · exact .inr ⟨_,t,e,a,eq,v,fun _ u => (mem_filter.mp u).2⟩
  have c := card_filter_add_card_filter_not (s:=univ) (fun i => P i e f)
  rw [card_univ,Fintype.card_fin] at c
  refine .inl ⟨univ.filter (fun i => ¬P i e f),by omega,f,b,eq.symm,v.symm,?_⟩
  exact fun i u => (p i e a f b eq).resolve_left (mem_filter.mp u).2

end
end Voronoi.ColumnChoices
