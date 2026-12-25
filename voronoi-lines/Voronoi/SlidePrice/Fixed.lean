import Voronoi.SlidePrice.Signs

/-!
# Selecting the two reference edges
-/

namespace Voronoi.SlidePrice

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars Compression
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {R : Bool → α × α → α × α} {B : ℕ}

variable [Fintype ι] [LinearOrder ι]
variable [Fintype α]

theorem fixed (s : Sweep E Y p t (11*r+1) l)
    (d₀ : F ⊆ E) (q : Up F I Y) (v : Retains V)
    (w : StarLayers.Fixed V F I (colors E Y) P)
    (m : sameSign r l < I.card) (h₀ : Towers.logStar (Fintype.card α)+2 ≤ r) :
    ThinAt V F (cost (Fintype.card ι) r) := by
  refine WalkFees.middle w.tournament (by unfold LocalArms.price; positivity) ?_
  intro S L R _ t
  exact signs ⟨s,d₀,v,w,q,t⟩ m h₀

end
end Voronoi.SlidePrice
