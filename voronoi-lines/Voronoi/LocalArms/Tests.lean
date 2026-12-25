import Voronoi.LocalArms.West

/-!
# An interleaving order on the selected walk with its references
-/

namespace Voronoi.LocalArms

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars StarChecks Compression Chase
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α}

variable [Fintype ι] [LinearOrder ι]

theorem Chosen.order (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) :
    WeakOrder.Order (Y z i) Prod.fst Prod.snd W (expandSet R W) τ := by
  refine ⟨expanded,q.oriented w b,b.good.test,?_,?_⟩
  · intro e m
    exact ⟨_,in_expanded m true,(q.west w b m).1,(q.west w b m).2,q.sign w b m⟩
  intro e m
  have t := StarChecks.opposite (q.oriented w b (expanded m))
    (q.west w b m) (q.east w b m)
    (b.good.test (in_expanded m true) (in_expanded m false)) (q.sign w b m)
  exact ⟨_,in_expanded m false,(q.east w b m).1,(q.east w b m).2,t⟩

end
end Voronoi.LocalArms
