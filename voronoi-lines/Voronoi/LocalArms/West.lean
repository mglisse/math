import Voronoi.LocalArms.Around

/-!
# The common sign survives the choice of observing edge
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

theorem Chosen.long (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) (m : e ∈ W) (a : Bool) :
    score (Y z i) a e < score (Y z i) a (R a e) :=
  b.good.rise (q.range w b) q.same q.fixed (q.refs.contains w) b.layer
    (expanded m) (in_expanded m a) (q.refs.atEnd (w m) a).2.symm
    (q.refs.order (w m) a () (mem_univ _))

theorem Chosen.west (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) (m : e ∈ W) :
    (R true e).2 = e.2 ∧ (Y z i).r (R true e).1 < (Y z i).r e.1 :=
  StarChecks.west q.same (q.refs.atEnd (w m) true).2.symm (q.long w b m _)

theorem Chosen.east (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) (m : e ∈ W) :
    (R false e).1 = e.1 ∧ (Y z i).r e.2 < (Y z i).r (R false e).2 :=
  StarChecks.east q.same (q.refs.atEnd (w m) false).2.symm (q.long w b m _)

theorem Chosen.sign (q : Chosen V E F S P I Y R p t k l) (w : W ⊆ S)
    (b : Trial E W I Y R k z i τ) (m : e ∈ W) :
    (Y z i).side (R true e).1 (R true e).2 e.1 = τ := by
  rw [q.sweep.signs z b.mem e (q.sub (q.refs.sub (w m))) i]
  exact b.tags e m

end
end Voronoi.LocalArms
