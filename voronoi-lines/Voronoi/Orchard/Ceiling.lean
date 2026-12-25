import Voronoi.Orchard.Rank

/-!
# A small set of possible upper bounds for the rank
-/

namespace Voronoi.Orchard

open Finset Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B : Finset ℕ}
open Repetition (row bits bits_large)
open Endpoint (Grid tier ref)

theorem above (k r : ℕ) (h : i < u) : i < Recursive.ceiling k r u i := by
  induction r generalizing u with
  | zero => exact h
  | succ r ih =>
    rw [Recursive.ceiling]
    split
    · exact h
    next e => exact ih (lt_of_not_ge e)

def limits (r M : ℕ) := Recursive.cuts (r+1) r (bits M+1)
def cap (r M : ℕ) := Recursive.ceiling (r+1) r (bits M+1)

def step (r M i : ℕ) := ((limits r M).filter (· ≤ i)).card

theorem step_mono (r M : ℕ) : Monotone (step r M) := by
  intro i j h
  apply card_le_card
  intro t m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans h⟩

theorem step_room (r M i : ℕ) : step r M i ≤ r+1 :=
  (card_le_card (filter_subset _ _)).trans (Recursive.few ..)

theorem step_below (h : i < bits M+1) (e : step r M i = step r M j) :
    j < cap r M i := by
  by_contra! p
  have l : i < cap r M i := above _ _ h
  unfold step at e
  refine e.not_lt (card_lt_card ((ssubset_iff_of_subset ?_).mpr ?_))
  · intro t m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans (l.le.trans p)⟩
  · exact ⟨_,mem_filter.mpr ⟨Recursive.listed ..,p⟩,fun v => l.not_ge (mem_filter.mp v).2⟩

end
end Voronoi.Orchard
