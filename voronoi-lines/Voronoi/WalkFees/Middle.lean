import Voronoi.WalkLabels.Graph

/-!
# Selecting earlier and later edges in a single tournament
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

abbrev factor := 2^23

theorem middle (u : Tournament fun _ : Unit => P) (l : 0 < q)
    (test : ∀ F L R, Later V E F univ (fun _ : Unit => rev P) L →
      Later V E F univ (fun _ : Unit => P) R → ThinAt V F q) :
    ThinAt V E (factor*q) := by
  have cmp : expand (Fintype.card Unit) (expand (Fintype.card Unit) q) ≤ factor*q := by
    simp only [Fintype.card_unit,expand,Tournament.shrink,factor]
    omega
  refine Thin.mono (references (W:=univ) u ?_) cmp
  intro F U _ l' L R b h
  have a : U = univ := by
    rw [card_univ,Fintype.card_unit] at l'
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < U.card by omega)
    exact eq_univ_of_forall fun j => Subsingleton.elim i j ▸ m
  rw [a] at b h
  exact test _ L R b h

theorem applied {R : Bool → α × α → α × α}
    (b : Later V E F univ (fun _ : Unit => P) R) : Supported V E F P :=
  ⟨b.sub,fun _ m a => ⟨_,(b.atEnd m a).1,(b.atEnd m a).2.symm,b.order m a () (mem_univ _)⟩⟩

end
end Voronoi.WalkFees
