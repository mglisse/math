import Voronoi.CellEvents.Nodes
import Voronoi.FourthGrid.Price

/-!
# Counting observed pairs on a traversal with separating events
-/

namespace Voronoi.CellEvents

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches Timeline
open scoped Classical
noncomputable section

variable {E α : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable [Fintype α] {w : Node f → ℕ} {U : Finset (α × α)}
variable {T A B : Finset ℕ} {I : α × α → Finset ℕ} {P : α → Finset ℕ}
variable {F : α × α → Node f → Node f → Prop}
variable {C D K L n m h b : ℕ} {R : ℝ}

/-- No bound on the number of partners at a time is required. Only the
occupied part of the tree and the two sets of events enter the estimate. -/
theorem count (size : Fintype.card α ≤ 2^h) (card : T.card ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (pb : 0 < b)
    (test : PathGrid.PathTest F h (D*2) b C R) (tr : Traversal w)
    (realized : ∀ i ∈ T, ∃ A, w A = i)
    (obs : ∀ e, ∀ i ∈ I e, ∃ A, w A = i ∧ F e A A)
    (z : ∀ e, (I e).Nonempty → e ∈ U)
    (s : Inside U I T) (v : Valid P T) (c : Charged univ I P) :
    mass U I ≤ FourthGrid.fee D m b h * U.card + FourthGrid.fee D m b h * C * weight P := by
  rcases T.eq_empty_or_nonempty with small | t
  · have zero : mass U I = 0 := by
      apply sum_eq_zero
      intro e a
      exact Nat.eq_zero_of_le_zero ((card_le_card (s e a)).trans (card_eq_zero.mpr small).le)
    rw [zero]
    exact Nat.zero_le _
  letI : Nonempty ↥T := t.to_subtype
  choose u read using (fun i : ↥T => realized _ i.property)
  have ord : StrictMono (w ∘ u) := by
    intro i j l
    change w (u i) < w (u j)
    rw [read,read]
    exact l
  have small : Fintype.card ↥T ≤ 2^h := (Fintype.card_coe _).trans_le card
  apply apply_budget _ s v c
  exact FourthGrid.budget (Node.ranks tr) (fun _ => mem_univ _) ord size small
    (support z) o (Node.packing pack) (Node.packing pk) pb
    (test _ u _ _ small (located tr read obs))

end
end Voronoi.CellEvents
