import Voronoi.WalkFees.Middle

/-!
# Constructing increasing paths from all the surviving endpoints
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

theorem march (u : Tournament fun _ : Unit => P) (l : 0 < q)
    (d : Paths V S E P Z m)
    (test : ∀ F Z', Paths V F E P Z' (m+h) → ThinAt V F q) :
    ThinAt V S (factor^h*q) := by
  induction h generalizing m S Z with
  | zero => rw [pow_zero,one_mul]; exact test _ _ d
  | succ h ih =>
    rw [pow_succ',mul_assoc]
    refine middle u (by unfold factor; positivity) ?_
    intro F L R _ t
    have d' := Fast.grow t (mem_univ ()) (Subset.refl F) (fewer d (t.contains Subset.rfl))
    exact ih d' (by rwa [show m+1+h = m+(h+1) by omega])

theorem nine (u : Tournament fun _ : Unit => P) (l : 0 < q)
    (test : ∀ F Z', Paths V F E P Z' 9 → ThinAt V F q) :
    ThinAt V E (factor^9*q) :=
  march (h:=9) u l (Fast.trivial V E P) test

end
end Voronoi.WalkFees
