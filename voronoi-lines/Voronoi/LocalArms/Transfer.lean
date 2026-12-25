import Voronoi.LocalArms.Tests

/-!
# The terminal affine inequality on a successful layer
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

theorem Chosen.lt (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) (v : Face V W P n a e f) :
    value (RawArms.gap p e) (t i z) < value (RawArms.gap p f) (t i z) := by
  refine RawArms.affine (q.sweep.rank z b.mem i) (q.order w b) q.same ?_ v
  intro x y a m n eq h
  exact b.good.rise (q.range w b) q.same q.fixed (q.refs.contains w) b.layer
    (expanded m) (expanded n) eq h

theorem Chosen.subset (q : Chosen V E F S P I Y R p t k l) (v : U ⊆ S) :
    U ⊆ E := v.trans (q.refs.sub.trans q.sub)

end
end Voronoi.LocalArms
