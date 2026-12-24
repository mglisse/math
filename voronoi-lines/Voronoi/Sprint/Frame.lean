import Voronoi.Chase.Restrict

/-!
# Local comparisons for the intervals at one role
-/

namespace Voronoi.Sprint

open Finset Fast Compression Chase
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}
variable {C : Stamp h}

/-- The extra edges in S give one later edge at every endpoint in T.
Here later means later in the selected order Q, which may be reversed. -/
structure Frame (V : Bool → α → β) (S T : Finset α) (Q : α → α → Prop)
    (p : Track α) (h M : ℕ) (C : Stamp h) : Prop where
  rich : Rich V h M C
  up : Uphill α h C
  rules : Rules V S Q p h M
  stamps : ∀ e ∈ S, stamp h p e = C
  support : Supported V S T Q

def Outer (p : Track α) (T : Finset α) (a : Bool) (i : ℕ) :=
  ∀ ⦃e⦄, e ∈ T → high p (!a) i e

theorem Frame.outer (v : Frame V S T Q p h M C) (m : e ∈ T)
    (b : high p a i e) (l : i < h) : Outer p T a (i+1) := by
  intro f n
  exact v.rich.alternate (v.stamps _ (v.support.1 n)) l
    (((imitate (v.stamps _ (v.support.1 m)) (v.stamps _ (v.support.1 n))).sign l.le).mp b)

theorem Frame.same (v : Frame V S T Q p h M C) (m : e ∈ T) (n : f ∈ T)
    (eq : V a e = V a f) (l : i ≤ h) : p a i e = p a i f :=
  v.rules.same (v.support.1 m) (v.support.1 n) a eq _ l

theorem Frame.keep (v : Frame V S T Q p h M C) (m : Move V T P (!a) e f)
    (l : i ≤ h) : p a i e = p a i f :=
  v.same m.old m.new (by simpa using m.keep) l

end
end Voronoi.Sprint
