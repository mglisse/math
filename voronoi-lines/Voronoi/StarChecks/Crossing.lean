import Voronoi.StarChecks.Agreement

/-!
# Each ordered pair of labels can lose at most one layer
-/

namespace Voronoi.StarChecks

open Finset Fast Reach OffsetOrder OffsetWalks Slopes MiddleLayers AffineStars
open WeakOrder (Sketch)
open scoped Classical
noncomputable section

variable {α β ι : Type} {E F S T U W : Finset (α × α)}
variable {V : Bool → α × α → β} {P : α × α → α × α → Prop}
variable {a b τ : Bool} {e f g x y z u v w : α × α}
variable {i j : ι} {I J : Finset ι} {k r n h m l d : ℕ}
variable {p : α → Form} {t : ι → α × α → ℝ} {Y : α × α → ι → Sketch α h}
variable {o o' : Sketch α h}
variable {N : Finset (α × α)}

variable [Fintype ι] [LinearOrder ι]

theorem compare (s : Sweep E Y p t k l) (m : z ∈ E) (u v : α) :
    Usually 1 (fun i => Agree Y z (near E z (zone k)) i u v) := by
  have w : AffinePieces.Ordered (near E z (zone k)) t :=
    fun _ _ lt => s.times z m (mem_univ _) (mem_univ _) lt
  refine usually ((AffinePieces.crossing w (p u) (p v)).map ?_)
  intro i h x a
  rw [s.rank x (mem_near.mp a).last,s.rank z m]
  exact h x a z (OffsetWalks.same m)

theorem agree (s : Sweep E Y p t k l) (m : z ∈ E) (e f : α × α) :
    Usually 4 (fun i => ∀ a b, Agree Y z (near E z (zone k)) i (ends a e) (ends b f)) := by
  have t := (compare s m e.1 f.1).and (compare s m e.1 f.2)
  have w := (compare s m e.2 f.1).and (compare s m e.2 f.2)
  refine (t.and w).imp ?_
  intro _ d a b
  cases a <;> cases b
  · exact d.1.1
  · exact d.1.2
  · exact d.2.1
  exact d.2.2

end
end Voronoi.StarChecks
