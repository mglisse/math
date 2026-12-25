import Voronoi.RowMarks.Numbered

/-!
# Five edges suffice at each retained incidence
-/

namespace Voronoi.RowMarks

open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S T E U W : Finset α} {l r : ℝ} {e f k : α} {p : α → ℝ}
variable {n m i j : ℕ} {a : ℕ → α}

structure Gap (p : α → ℝ) (l r : ℝ) (S : Finset α) (e : α) (W : Finset α) : Prop where
  hit : e ∈ W
  low : ∃ f ∈ W, p f = l
  high : ∃ f ∈ W, p f = r
  left : ∃ f ∈ W, l < p f ∧ p f < p e
  right : ∃ f ∈ W, p e < p f ∧ p f < r ∧ ∀ g ∈ S, p e < p g → p f < p g

theorem Gap.middle (u : Gap p l r S e W) : l < p e ∧ p e < r := by
  obtain ⟨_,_,a,b⟩ := u.left
  obtain ⟨_,_,c,d,_⟩ := u.right
  exact ⟨a.trans b,c.trans d⟩

theorem Gap.mono (u : Gap p l r S e W) (w : W ⊆ U) (t : T ⊆ S) : Gap p l r T e U := by
  obtain ⟨a,m,v⟩ := u.low
  obtain ⟨b,n,z⟩ := u.high
  obtain ⟨c,k,o⟩ := u.left
  obtain ⟨d,h,q,g,y⟩ := u.right
  exact ⟨w u.hit,⟨a,w m,v⟩,⟨b,w n,z⟩,⟨c,w k,o⟩,
    ⟨d,w h,q,g,fun i l => y i (t l)⟩⟩

def five (a : ℕ → α) (n i : ℕ) :=
  ({a 0,a 1,a (slot i),a (slot i+1),a (n-1)} : Finset _)

theorem small (a : ℕ → α) (n i : ℕ) : (five a n i).card ≤ 5 := by
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
  simpa only [card_singleton] using card_insert_le (a (slot i+1)) ({a (n-1)} : Finset α)

end
end Voronoi.RowMarks
