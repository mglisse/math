import Voronoi.OffsetOrder.Balance

/-!
# Short walks in the line graph of a bipartite graph
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

def Meet (e f : β × β) := e.1 = f.1 ∨ e.2 = f.2

theorem Meet.swap (p : Meet e f) : Meet f e := p.imp Eq.symm Eq.symm

theorem Meet.at_end (p : ends a e = ends a f) : Meet e f := by
  cases a
  · exact .inl p
  exact .inr p

inductive Steps (E : Finset (β × β)) (e : β × β) : ℕ → β × β → Prop where
  | start (m : e ∈ E) : Steps E e 0 e
  | next {n f g} (p : Steps E e n f) (s : Meet f g) (m : g ∈ E) : Steps E e (n+1) g

namespace Steps

theorem root (p : Steps E e n f) : e ∈ E := by induction p <;> assumption

theorem last (p : Steps E e n f) : f ∈ E := by cases p <;> assumption

theorem long (p : Steps E e n f) (l : n ≤ m) : Steps E e m f := by
  induction l with
  | refl => exact p
  | step _ ih => exact .next ih (.inl rfl) p.last

theorem sub (p : Steps E e n f) (l : E ⊆ S) : Steps S e n f := by
  induction p with
  | start u => exact .start (l u)
  | next _ s u ih => exact .next ih s (l u)

theorem join (p : Steps E e n f) (q : Steps E f m k) : Steps E e (n+m) k := by
  induction q with
  | start => exact p
  | next _ s u ih => exact .next ih s u

theorem flip (p : Steps E e n f) : Steps E f n e := by
  induction p with
  | start t => exact .start t
  | @next n f g u s m ih =>
    rw [Nat.add_comm]
    exact (Steps.next (.start m) s.swap u.last).join ih

end Steps

end
end Voronoi.OffsetWalks
