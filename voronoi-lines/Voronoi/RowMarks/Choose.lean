import Voronoi.RowMarks.Witness

/-!
# The total cost of discarding alternate entries
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

variable {v : α → β} {x : β} {F : β → Finset α}

variable {L R : β → ℝ} {Y : Finset β}

theorem split (E : Finset α) (v : α → β) (Y : Finset β) (sub : E.image v ⊆ Y) :
    E.card = ∑ x ∈ Y, (here E v x).card :=
  card_eq_sum_card_fiberwise (f:=v) (fun _ m => sub (mem_image_of_mem _ m))

namespace Marks

variable (q : Marks E v p L R F)
include q

theorem fiber (x : β) : here (kept E v F) v x = F x := by
  ext e
  constructor
  · intro m
    obtain ⟨a,b⟩ := mem_filter.mp m
    rw [← b]
    exact (mem_filter.mp a).2
  intro t
  obtain ⟨a,b⟩ := mem_filter.mp (q.sub x t)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by rwa [b]⟩,b⟩

theorem total : E.card ≤ 4*(E.image v).card + 2*(kept E v F).card := by
  have sub : (kept E v F).image v ⊆ E.image v := image_mono v kept_sub
  calc
    _ = ∑ x ∈ E.image v, (here E v x).card := split _ _ _ Subset.rfl
    _ ≤ ∑ x ∈ E.image v, (4 + 2*(F x).card) := sum_le_sum (fun x _ => q.count x)
    _ = _ := by
      rw [split _ _ _ sub,sum_add_distrib,← mul_sum]
      simp only [q.fiber,sum_const,smul_eq_mul,Nat.mul_comm (E.image v).card]

theorem offer (m : e ∈ kept E v F) :
    ∃ W ⊆ here E v (v e), W.card ≤ 5 ∧
      Gap p (L (v e)) (R (v e)) (here (kept E v F) v (v e)) e W := by
  rw [q.fiber]
  exact q.test _ e (mem_filter.mp m).2

end Marks

end
end Voronoi.RowMarks
