import Voronoi.RawArms.Change

/-!
# The longer interval contains the shorter interval
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder
open scoped Classical
noncomputable section

variable {α β γ : Type} {n m k h : ℕ} {S T E F : Finset α}
variable {V : Bool → α → β} {U : Bool → α → γ}
variable {P Q : α → α → Prop} {a τ : Bool} {e f g z : α} {v w : α → β} {o : Sketch β h}

theorem right (p : WeakOrder.Pair o v w T e f) (d : Order o v w S T τ)
    (m : e ∈ S) (n : f ∈ S) (k : z ∈ S) (eq : v f = v z)
    (rise : span o v w f < span o v w z) :
    o.r (v z) ≤ o.r (v e) ∧ o.r (w e) < o.r (w z) := by
  have t := p.overtake d m n k eq (wider eq rise)
  rw [← eq]
  exact ⟨p.ends.elim (fun h => h ▸ le_rfl) (fun u => u.1.le),t⟩

def Contains (o : Sketch β h) (V : Bool → α → β) (e z : α) :=
  o.r (V false z) ≤ o.r (V false e) ∧ o.r (V true e) ≤ o.r (V true z) ∧
  (o.r (V false z) < o.r (V false e) ∨ o.r (V true e) < o.r (V true z))

end
end Voronoi.RawArms
