import Voronoi.Runs.Lift
import Voronoi.Runs.Erase
import Voronoi.Rounding.Flow

/-!
# Returning to ordinary labels for price events and outgoing lists
-/

namespace Voronoi.Runs

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : β × β → Finset ι} {E F : Finset (β × β)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ} {f : β → α}

/-- The actual demands forget the names. The same occurrence can be
covered by several names. -/
def demands (f : β → α) (E : Finset (β × β)) (A : β × β → Finset ι) (u : α × α) :=
  (E.filter fun e => edge f e = u).biUnion A

omit [Fintype α] in
theorem requests (e : α × α) (S : Finset ι) (h : S ⊆ demands f E A e) :
    S.card ≤ ∑ j ∈ E.filter (fun j => edge f j = e), (A j ∩ S).card := by
  apply le_trans _ (card_biUnion_le (t:=fun j => A j ∩ S))
  apply card_le_card
  intro i m
  obtain ⟨j,l,b⟩ := mem_biUnion.mp (h m)
  exact mem_biUnion.mpr ⟨j,l,mem_inter.mpr ⟨b,m⟩⟩

theorem budget_of_estimate [Fintype ι] (size : Fintype.card ι ≤ m) (est : Estimate b m X Y)
    (test : Test f E A b D) :
    Rounding.Budget (demands f E A) (X * E.card) (Y * D) := by
  intro C P sub charge
  let H := fun e => A e ∩ C (edge f e)
  have pay : Charged E H (P ∘ f) := by
    intro e _
    have c := charge (edge f e) (mem_univ _)
    exact ⟨c.1.sub inter_subset_right,c.2.sub inter_subset_right⟩
  have sm : Test f E H b D := by
    intro F z p
    exact test F z (p.weaken (fun _ _ => inter_subset_left))
  apply le_trans _ (from_ordinary (T:=univ) est (by rwa [card_univ]) (fun _ _ => subset_univ _)
    (fun _ => subset_univ _) pay sm)
  unfold mass
  rw [← sum_fiberwise E (edge f) (fun e => (H e).card)]
  refine sum_le_sum fun e _ => le_trans (requests e _ (sub e)) ?_
  refine sum_le_sum fun j l => ?_
  simp only [H,(mem_filter.mp l).2, le_refl]

theorem budget [Fintype ι] (size : Fintype.card ι ≤ 2^h) (q : 0 < b)
    (test : Test f E A b D) :
    Rounding.Budget (demands f E A) (factor b h * E.card) (factor b h * D) := budget_of_estimate size (Repetition.estimate q h) test

theorem flow [Fintype ι] (size : Fintype.card ι ≤ 2^h) (q : 2 ≤ b)
    (l : DisjointRuns f E A)
    (test : ∀ F ⊆ E, Many F A b → Cheap (F.image (edge f)) D)
    (s : Rounding.Small (demands f E A)) (pos : 0 < factor b h * E.card) :
    Nonempty (Rounding.Flow (demands f E A) (4*(factor b h*E.card))
      (Rounding.scale (factor b h*D))) :=
  Rounding.flow (budget size (by omega : 0 < b) (erase l q test)) s pos

end
end Voronoi.Runs
