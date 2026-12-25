import Voronoi.WalkFees.Supports

/-!
# All edges with the same locally constant palette
-/

namespace Voronoi.WalkFees

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts WalkLabels
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

def charge (r : ℕ) := factor^4*(65 + 4*2^((r+1)*916))

theorem pos (r : ℕ) : 0 < charge r := by
  unfold charge factor
  positivity

theorem same (d : Test V E S P Z A c (11*r+1) M) (b : Exact E c p t)
    (h : 2*E.card ≤ Towers.tower r) (u : Tournament fun _ : Unit => P) :
    ThinAt V S (charge r) := by
  unfold charge
  rw [show factor^4 = factor*factor^3 by rw [← pow_succ'],mul_assoc]
  refine supported u (by unfold factor; positivity) ?_
  intro T x y
  exact reserve_three u (by positivity) fun _ q => WalkLabels.bound d b h u x y q

end
end Voronoi.WalkFees
