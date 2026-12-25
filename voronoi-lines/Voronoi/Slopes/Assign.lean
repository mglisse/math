import Voronoi.Slopes.Compare

/-!
# A single real label for each endpoint after fixing two bits
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

variable {L : Bool → α → View}

structure Readings (V : Bool → α → β) (E : Finset α) (P : α → α → Prop)
    (L : Bool → α → View) (b : Bool) (k : ℕ) : Prop where
  same : ∀ ⦃e f a⦄, e ∈ E → f ∈ E → V a e = V a f → L a e = L a f
  face : ∀ ⦃e f a n⦄, Face V E P n a e f → n ≤ k →
    if b then Before (L a e) (L a f) else Before (L a f) (L a e)

def bits (L : Bool → α → View) (e : α) (a : Bool) := decide (L a e).steep

def number (b : Bool) (v : View) := if b then reading v else -reading v

theorem Readings.order (d : Readings V E P L b k) (s : S ⊆ E)
    (same : ∀ e ∈ S, ∀ f ∈ S, bits L e = bits L f)
    (w : Face V S P n a e f) (l : n ≤ k) :
    number b (L a e) < number b (L a f) := by
  have t : (L a e).steep ↔ (L a f).steep := by
    simpa [bits] using congrFun (same e w.left f w.right) a
  have h := d.face (w.mono s) l
  unfold number
  split at h
  next y => rw [if_pos y,if_pos y]; exact h.order t
  next y => rw [if_neg y,if_neg y]; exact neg_lt_neg (h.order t.symm)

end
end Voronoi.Slopes
