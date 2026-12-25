import Voronoi.RawArms.Ends

/-!
# An inequality for the actual positions
-/

namespace Voronoi.RawArms

open Finset Reach Fast Chase WeakOrder
open scoped Classical
noncomputable section

variable {α β γ : Type} {n m k h : ℕ} {S T E F : Finset α}
variable {V : Bool → α → β} {U : Bool → α → γ}
variable {P Q : α → α → Prop} {a τ : Bool} {e f g z : α} {v w : α → β} {o : Sketch β h}

theorem longer {x : β → ℝ} (r : ∀ a b, o.r a < o.r b ↔ x a < x b)
    (c : Contains o V e f) :
    x (V true e) - x (V false e) < x (V true f) - x (V false f) := by
  have u := le_of_not_gt fun h => c.1.not_gt ((r _ _).mpr h)
  have v := le_of_not_gt fun h => c.2.1.not_gt ((r _ _).mpr h)
  rcases c.2.2 with t|t
  · linarith only [v,(r _ _).mp t]
  linarith only [u,(r _ _).mp t]

theorem compare {x : β → ℝ} (r : ∀ a b, o.r a < o.r b ↔ x a < x b)
    (d : Order o (V false) (V true) S T τ)
    (u : Includes U V S P (ascend (length o V))) (l : Face U S P n a e f) :
    x (V true e) - x (V false e) < x (V true f) - x (V false f) :=
  longer r (contain d (change u l))

end
end Voronoi.RawArms
