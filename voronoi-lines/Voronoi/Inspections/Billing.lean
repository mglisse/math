import Voronoi.Schedules.Start

/-!
# Charging copies of vertices once for each proposed cut
-/

namespace Voronoi.Inspections

open Finset Schedules
open scoped Classical
noncomputable section

variable {A F X Y : Type} {m i j n t B M r d s : ℕ}
variable {p : Plan A F m} {u v w : A × F}

variable [Fintype X] [Fintype Y]

def atTime (C : X → Finset ℕ) (t : ℕ) := univ.filter (fun x => t ∈ C x)

theorem bills (C : X → Finset ℕ) (T : Finset ℕ) (b : ∀ x, (C x).card ≤ B) :
    ∑ t ∈ T, (atTime C t).card ≤ Fintype.card X * B := by
  simp only [atTime,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : X, B := by
      apply sum_le_sum
      intro x _
      rw [← card_filter]
      exact (card_le_card (show T.filter (fun t => t ∈ C x) ⊆ C x from
        fun _ h => (mem_filter.mp h).2)).trans (b x)
    _ = _ := by simp

theorem charges {E : X → Y → Prop} (h : Forest E)
    (C : X → Finset ℕ) (D : Y → Finset ℕ) (t : ℕ) :
    size E (atTime C t) (atTime D t) ≤ (atTime C t).card + (atTime D t).card := by
  by_cases a : (atTime C t).Nonempty
  · exact (h.bound (by have := card_pos.mpr a; omega)).le
  simp [not_nonempty_iff_eq_empty.mp a,size]

end
end Voronoi.Inspections
