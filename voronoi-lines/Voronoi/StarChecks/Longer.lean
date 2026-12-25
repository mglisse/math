import Voronoi.StarChecks.Direction

/-!
# The two longer references force opposite signs
-/

namespace Voronoi.StarChecks

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {N : Finset (α × α)}

theorem opposite (a : (Y z i).r e.1 < (Y z i).r e.2)
    (l : x.2 = e.2 ∧ (Y z i).r x.1 < (Y z i).r e.1)
    (r : y.1 = e.1 ∧ (Y z i).r e.2 < (Y z i).r y.2)
    (c : (Y z i).check x.1 x.2 y.1 y.2) (t₀ : (Y z i).side x.1 x.2 e.1 = τ) :
    (Y z i).side y.1 y.2 e.2 = !τ := by
  have b := c.2 (by rw [r.1]; exact l.2) (by rw [r.1,l.1]; exact a)
    (by rw [l.1]; exact r.2)
  rw [← r.1] at t₀
  rw [t₀,l.1] at b
  exact Bool.eq_not_of_ne b.symm

end
end Voronoi.StarChecks
