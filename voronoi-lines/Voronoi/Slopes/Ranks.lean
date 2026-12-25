import Voronoi.Slopes.Assign
import Voronoi.Exponent.Blocks

/-!
# Ranking the endpoint labels and adding the two ranks
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

variable {L : Bool → α → View}

open Exponent.Ordered

theorem Readings.color (d : Readings V E P L b k) (s : S ⊆ E)
    (same : ∀ e ∈ S, ∀ f ∈ S, bits L e = bits L f)
    (u : Tournament fun _ : Unit => P) :
    ∃ c, Proper V S c k (2*E.card) := by
  let R (a : Bool) (e : α) := number b (L a e)
  let B (a : Bool) (e : α) := rank (E.image (R a)) (R a e)
  have cond : Ends V S P B k E.card := by
    refine ⟨?_,?_,?_⟩
    · intro e m a
      exact (rank_lt (mem_image_of_mem (R a) (s m))).le.trans card_image_le
    · intro e f a m n x
      exact congrArg (fun v => rank (E.image (R a)) (number b v)) (d.same (s m) (s n) x)
    · intro e f a n w t
      exact (rank_order (mem_image_of_mem (R a) (s w.left))
        (mem_image_of_mem (R a) (s w.right))).mpr (d.order s same w t)
  exact ⟨_,proper u cond.clear⟩

end
end Voronoi.Slopes
