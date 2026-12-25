import Voronoi.WeakOrder.Sketch

/-!
# An order, signs, and reference edges through the two ends of each edge

Use S for the edges of the walk, T for the larger test including
the reference edges. The right reference reaches westwards.
-/

namespace Voronoi.WeakOrder

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Sketch β h}

def span (o : Sketch β h) (v w : α → β) (e : α) := o.r (w e) - o.r (v e)

def sign (o : Sketch β h) (v w : α → β) (e : α) := o.side (v e) (w e)

def Up (o : Sketch β h) (v w : α → β) (S : Finset α) :=
  ∀ ⦃e⦄, e ∈ S → o.r (v e) < o.r (w e)

structure Order (o : Sketch β h) (v w : α → β) (S T : Finset α) (τ : Bool) : Prop where
  sub : S ⊆ T
  up : Up o v w T
  test : ∀ ⦃e f⦄, e ∈ T → f ∈ T → o.check (v e) (w e) (v f) (w f)
  west : ∀ ⦃e⦄, e ∈ S → ∃ t ∈ T, w t = w e ∧ o.r (v t) < o.r (v e) ∧ sign o v w t (v e) = τ
  east : ∀ ⦃e⦄, e ∈ S → ∃ t ∈ T, v t = v e ∧ o.r (w e) < o.r (w t) ∧ sign o v w t (w e) = !τ

theorem rev_span (o : Sketch β h) (v w : α → β) : span o.rev w v = span o v w := by
  funext e
  have := o.cap (w e)
  have := o.cap (v e)
  simp only [Sketch.rev,span]
  omega

namespace Order

theorem reverse (d : Order o v w S T τ) : Order o.rev w v S T (!τ) := by
  refine ⟨d.sub,fun _ e => o.rev_lt.mpr (d.up e),
    fun _ _ e f => o.rev_check _ _ _ _ (d.test e f) (d.test f e),?_,?_⟩
  · intro e a
    obtain ⟨t,u,i,r,s⟩ := d.east a
    exact ⟨t,u,i,o.rev_lt.mpr r,s⟩
  intro e a
  obtain ⟨t,u,i,r,s⟩ := d.west a
  rw [Bool.not_not]
  exact ⟨t,u,i,o.rev_lt.mpr r,s⟩

theorem atWest (d : Order o v w S T τ) (m : e ∈ S) (n : f ∈ S)
    (eq : o.r (v e) = o.r (v f)) (lt : o.r (w e) < o.r (w f)) : sign o v w f (w e) = !τ := by
  obtain ⟨t,a,b,l,s⟩ := d.west m
  have q := (d.test a (d.sub n)).2 (eq ▸ l : o.r (v t) < o.r (v f))
  specialize q (by rw [b,← eq]; exact d.up (d.sub m)) (by rw [b]; exact lt)
  change sign o v w f (w e) = _
  unfold sign at s ⊢
  rw [o.same eq (v t) (w t)] at s
  rw [← b]
  exact Bool.eq_not_of_ne (by rw [← s]; exact q.symm)

theorem atEast (d : Order o v w S T τ) (m : e ∈ S) (n : f ∈ S)
    (eq : o.r (w e) = o.r (w f)) (lt : o.r (v f) < o.r (v e)) : sign o v w f (v e) = τ := by
  have g := d.reverse.atWest m n (congrArg (fun x => 2^h-1-x) eq) (o.rev_lt.mpr lt)
  rw [Bool.not_not] at g
  exact g

end Order

end
end Voronoi.WeakOrder
