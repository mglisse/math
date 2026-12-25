import Voronoi.WalkLabels.Readings

/-!
# A density estimate with prescribed paths and a common palette
-/

namespace Voronoi.WalkLabels

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks WalkCharts Slopes
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}
variable {c : α × α → α × α → ℕ}
variable {p : α × α → Slopes.Form} {t : α × α → ℝ}

theorem bound (d : Test V E S P Z A c (11*r+1) M) (u : Exact E c p t)
    (h₀ : 2*E.card ≤ Towers.tower r) (q : Tournament fun _ : Unit => P)
    (b : Supported V S T (rev P)) (h : Supported V S T P) (r₀ : Reserve V T U P) :
    ThinAt V U (65 + 4 * 2^((r+1)*916)) := by
  by_cases small : ThinAt V U 65
  · exact Thin.mono small (Nat.le_add_right ..)
  have rich := d.plentiful q ⟨r₀.sub.trans b.1,fun e m => b.2 e (r₀.sub m)⟩
    ⟨r₀.sub.trans h.1,fun e m => h.2 e (r₀.sub m)⟩ small
  exact Thin.mono (density (readings d u rich b h r₀)
    ((Nat.mul_le_mul_left 2 (card_le_card (r₀.sub.trans
      (h.1.trans (inside d.selected))))).trans h₀) q) (Nat.le_add_left ..)

end
end Voronoi.WalkLabels
