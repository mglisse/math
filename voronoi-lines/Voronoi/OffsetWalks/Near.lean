import Voronoi.OffsetWalks.Links

/-!
# An arm fits in a neighborhood of its initial edge
-/

namespace Voronoi.OffsetWalks

open Finset OffsetOrder Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

def near (E : Finset (β × β)) (e : β × β) (n : ℕ) :=
  E.filter (Steps E e n)

def Local (D : Ranges β) (E : Finset (β × β)) (h : ℕ) :=
  ∀ e ∈ E, Tests D (near E e (h+1))

theorem mem_near : f ∈ near E e n ↔ Steps E e n f :=
  ⟨fun p => (mem_filter.mp p).2,fun q => mem_filter.mpr ⟨q.last,q⟩⟩

theorem same (m : e ∈ E) : e ∈ near E e n :=
  mem_near.mpr ((Steps.start m).long (Nat.zero_le _))

theorem spread (p : f ∈ near E e n) (q : k ∈ near E e n) :
    Steps E f (n+n) k :=
  (mem_near.mp p).flip.join (mem_near.mp q)

theorem local_arm {P : β × β → β × β → Prop}
    (p : Arm ends E P f a n k) (t : Steps E e m f) (l : m+n ≤ h) :
    Arm ends (near E e h) P f a n k := by
  induction p generalizing m with
  | start => exact .start (mem_near.mpr (t.long l))
  | step _ v b p ih =>
    exact .step (mem_near.mpr (t.long (by omega))) v b
      (ih (.next t (.at_end v) p.root) (by omega))

theorem Local.adjacent (s : Local D E h) (m : e ∈ E) (n : f ∈ E) (v : Meet e f) :
    ∃ T, Nonempty (Chart D T) ∧ e ∈ T ∧ f ∈ T :=
  (s e m).two (same m) (mem_near.mpr ((Steps.next (.start m) v n).long (by omega)))

theorem Local.arms (s : Local D E h) (l : n ≤ h)
    (p : Arm ends E (Increasing D) e a n f)
    (q : Arm ends E (Increasing D) e (!a) (n+1) k) : Ahead D f k :=
  advance (s e p.root) (local_arm p (.start p.root) (by omega))
    (local_arm q (.start q.root) (by omega))

end
end Voronoi.OffsetWalks
