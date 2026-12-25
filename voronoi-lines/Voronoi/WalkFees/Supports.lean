import Voronoi.WalkFees.Paths

/-!
# Selecting the three successive extensions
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

variable {q : ℕ}

theorem supported (u : Tournament fun _ : Unit => P) (l : 0 < q)
    (test : ∀ F, Supported V S F (rev P) → Supported V S F P → ThinAt V F q) :
    ThinAt V S (factor*q) :=
  middle u l fun _ _ _ a b => test _ (applied a) (applied b)

theorem reserve_three (u : Tournament fun _ : Unit => P) (l : 0 < q)
    (test : ∀ U, Reserve V T U P → ThinAt V U q) :
    ThinAt V T (factor^3*q) := by
  rw [show factor^3*q = factor*(factor*(factor*q)) by ring]
  refine supported u (by unfold factor; positivity) ?_
  intro E _ s
  refine supported u (by unfold factor; positivity) ?_
  intro F _ t
  exact supported u l fun U _ v => test U (Dash.reserve s t v)

end
end Voronoi.WalkFees
