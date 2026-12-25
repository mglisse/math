import Voronoi.StarChecks.Together

/-!
# Orientations and incident comparisons at the observing edge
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

theorem Good.up (g : Good Y z N T i) (v : T ⊆ N) (u : Up F I Y) (s : T ⊆ F)
    (j : i ∈ I) : WeakOrder.Up (Y z i) Prod.fst Prod.snd T :=
  fun e m => (g.agree m m false true e (v m)).mp (u e (s m) i j)

theorem Good.score_lt (g : Good Y z (near E z (zone k)) T i) (v : T ⊆ near E z (room k))
    (j : e ∈ T) (w : f ∈ T) (eq : ends a e = ends a f)
    (q : earlier (colors E Y a i) e f) :
    score (Y z i) a e < score (Y z i) a f :=
  (g.same j w (base a (v j)) a).mp
    ((earlier_iff Y (mem_near.mp (v j)).last eq i
      (g.diff (base a (v j)) j w a eq (Cohesion.unequal q))).mp q)

end
end Voronoi.StarChecks
