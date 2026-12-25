import Voronoi.AffineStars.Scores

/-!
# The star comparisons are comparisons of affine functions
-/

namespace Voronoi.AffineStars

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}

variable [Fintype ι] [LinearOrder ι]

theorem Sweep.scores (s : Sweep E Y p t k l) (m : z ∈ E) (i : ι) (a : Bool) (x y : α × α) :
    score (Y z i) a x < score (Y z i) a y ↔
      value (line p a x) (t i z) < value (line p a y) (t i z) := by
  cases a
  · exact s.rank z m i _ _
  change (Y z i).rev.r x.1 < (Y z i).rev.r y.1 ↔
    value (-p x.1) (t i z) < value (-p y.1) (t i z)
  rw [Sketch.rev_lt,s.rank z m,minus,minus,neg_lt_neg_iff]

theorem Sweep.read (s : Sweep E Y p t k l) (m : x ∈ E) (n : y ∈ E)
    (eq : ends a x = ends a y) (d : x ≠ y) (i : ι) :
    earlier (colors E Y a i) x y ↔
      value (line p a x) (t i (center E a x)) < value (line p a y) (t i (center E a x)) :=
  (earlier_iff Y m eq i (s.diff _ (center_mem a m).1 i a x m y n eq d)).trans (s.scores (center_mem a m).1 i a x y)

end
end Voronoi.AffineStars
