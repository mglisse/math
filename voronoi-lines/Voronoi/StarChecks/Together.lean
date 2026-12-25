import Voronoi.StarChecks.Comparing

/-!
# Every center is still within the comparison neighborhood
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

def room (k : ℕ) := WalkCharts.radius k + 1

theorem zone_step {v : Finset (α × α)} (u : v ⊆ near E z (room k)) :
    v ⊆ near E z (zone k) :=
  fun _ m => mem_near.mpr ((mem_near.mp (u m)).long (by unfold room zone; omega))

theorem base (a : Bool) (x : e ∈ near E z (room k)) :
    center E a e ∈ near E z (zone k) :=
  mem_near.mpr ((mem_near.mp x).join (center_step a (mem_near.mp x).last))

theorem Good.same (g : Good Y z N T i) (j : e ∈ T) (w : f ∈ T) (u : x ∈ N) (a : Bool) :
    score (Y x i) a e < score (Y x i) a f ↔ score (Y z i) a e < score (Y z i) a f := by
  cases a
  · exact g.agree j w true true x u
  change (Y x i).rev.r e.1 < (Y x i).rev.r f.1 ↔
    (Y z i).rev.r e.1 < (Y z i).rev.r f.1
  rw [Sketch.rev_lt,Sketch.rev_lt]
  exact g.agree w j false false x u

end
end Voronoi.StarChecks
