import Voronoi.WalkCharts.Test

/-!
# A star and its extensions fit on one chart
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

variable {c : α × α → α × α → ℕ}

theorem Test.plentiful (d : Test V E S P Z A c k M)
    (u : Tournament fun _ : Unit => P)
    (b : Supported V S T (rev P)) (t : Supported V S T P) (large : ¬ ThinAt V T 65) :
    Plentiful V 4 M A := by
  intro a
  obtain ⟨W,s,m,eq⟩ := star_found large a
  obtain ⟨z,l⟩ := card_pos.mp (show 0 < W.card by omega)
  have st := inside d.selected
  have y := s.trans (t.1.trans st)
  have all : W ⊆ patch E z (core k + 3) T := by
    intro f v
    exact mem.mpr ⟨s v,((Steps.start (y l)).next (d.split (eq l v)) (y v)).long (by omega)⟩
  have early : Supported V (patch E z (reach k) S) (patch E z (core k + 3) T) (rev P) :=
    support d.split st b
  have late : Supported V (patch E z (reach k) S) (patch E z (core k + 3) T) P :=
    support d.split st t
  refine ⟨_,W,P,_,⟨m,all.trans late.1,eq,?_,?_,?_⟩,d.small (y l),d.colors z (y l)⟩
  · intro f g _ _ ne
    exact or_iff_not_imp_left.mpr (u.flip () ne)
  · intro f n
    obtain ⟨e,j,v,q⟩ := early.2 _ (all n) (!a)
    exact ⟨e,j,v.symm,q⟩
  · intro f n
    exact late.2 _ (all n) (!a)

end
end Voronoi.WalkCharts
