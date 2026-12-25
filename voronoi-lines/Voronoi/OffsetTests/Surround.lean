import Voronoi.OffsetRules.Chart
import Voronoi.OffsetWalks.Size

/-!
# Testing thirty edges near a common edge
-/

namespace Voronoi.OffsetTests

open Finset OffsetOrder OffsetWalks OffsetRules RowMarks
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {W : Finset (β × β)} {D : Ranges β} {P : β → ℝ}

/-- The order and heights are required on small sets alone. The extra step
of radius reaches the four other entries at a tested row. -/
def Tested (P : β → ℝ) (E : Finset (β × β)) (h : ℕ) :=
  ∀ e ∈ E, ∀ W ⊆ near E e (h+2), W.card ≤ 30 → Nonempty (Rules P W)

theorem Tested.below (q : Tested P E h) (s : S ⊆ E) : Tested P S h :=
  fun _ m _ b => q _ (s m) _ (fun _ n => mem_near.mpr ((mem_near.mp (b n)).sub s))

theorem Tested.diff (q : Tested P E h) (xb : (x,b) ∈ E) (xd : (x,d) ∈ E)
    (ne : b ≠ d) : P b ≠ P d := by
  let W := ({(x,b),(x,d)} : Finset _)
  have sub : W ⊆ near E (x,b) (h+2) := by
    refine insert_subset (same xb) (singleton_subset_iff.mpr (mem_near.mpr ?_))
    exact (Steps.next (.start xb) (show Meet (x,b) (x,d) from .inl rfl) xd).long (by omega)
  have size : W.card ≤ 30 :=
    (card_insert_le ..).trans (by rw [card_singleton]; decide)
  obtain ⟨t⟩ := q _ xb W sub size
  exact t.distinct (x:=x) (by simp [W]) (by simp [W]) ne

theorem Tested.independent (q : Tested P E h) :
    Independent E Prod.fst (fun e => P e.2) := by
  rintro ⟨x,b⟩ ⟨y,d⟩ m n t l
  change x = y at t
  subst y
  have u : b = d := by by_contra v; exact q.diff m n v l
  rw [u]

end
end Voronoi.OffsetTests
