import Voronoi.AffineStars.Centers

/-!
# Ordering the opposite endpoints in the direction of increasing length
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

def score (o : Sketch α h) (a : Bool) (x : α × α) :=
  if a then o.rev.r x.1 else o.r x.2

def colors (E : Finset (α × α)) (Y : α × α → ι → Sketch α h) (a : Bool) (i : ι) (x : α × α) :=
  score (Y (center E a x) i) a x

def line (p : α → Form) (a : Bool) (x : α × α) := if a then -p x.1 else p x.2

theorem score_ne (o : Sketch α h) (d : o.r (ends (!a) x) ≠ o.r (ends (!a) y)) :
    score o a x ≠ score o a y := by
  cases a
  · exact d
  exact o.rev_ne d

theorem earlier_iff (Y : α × α → ι → Sketch α h) (m : x ∈ E)
    (s : ends a x = ends a y) (i : ι)
    (d : (Y (center E a x) i).r (ends (!a) x) ≠ (Y (center E a x) i).r (ends (!a) y)) :
    earlier (colors E Y a i) x y ↔
      score (Y (center E a x) i) a x < score (Y (center E a x) i) a y := by
  unfold earlier colors
  rw [← center_eq m s]
  exact ⟨fun t => t.resolve_right (fun g => score_ne _ d g.1),Or.inl⟩

end
end Voronoi.AffineStars
