import Voronoi.Slopes.Change

/-!
# Two ways to transfer multiplicative separation to one fixed order
-/

namespace Voronoi.Slopes

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a b : Bool} {e f g : α} {k r n M : ℕ}

variable {u v : View}

theorem Before.stable (h : Before u v) (s : ¬v.steep) :
    value u.gap u.center < value v.gap v.center := by
  have t := not_lt.mp (fun d => s ⟨_,h.shared,_,h.own,d⟩)
  linarith only [t,h.pos _ h.shared,h.small _ h.shared]

theorem Before.slope (h : Before u v) (s : v.steep) : |u.gap.1| < |v.gap.1| := by
  obtain ⟨x,hx,y,hy,d⟩ := s
  have t : |value u.gap x - value u.gap y| < |value v.gap x - value v.gap y| := by
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    apply abs_lt.mpr
    constructor <;> linarith only [d,h.pos _ hx,h.pos _ hy,h.small _ hx,h.small _ hy]
  rw [change,change] at t
  exact lt_of_not_ge (fun bad => t.not_ge (mul_le_mul_of_nonneg_right bad (abs_nonneg _)))

theorem Before.order (h : Before u v) (agree : u.steep ↔ v.steep) :
    reading u < reading v := by
  unfold reading
  rw [if_congr agree rfl rfl]
  split
  next b => exact h.slope b
  next b => exact h.stable b

end
end Voronoi.Slopes
