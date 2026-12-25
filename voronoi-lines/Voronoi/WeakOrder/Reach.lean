import Voronoi.WeakOrder.Order

/-!
# Comparing the two sides at equal depths

For e on the right and f on the left the endpoints occur in order
v f, v e, w f, w e. Store the sign comparison for the inner interval.
The order test extends it to the outer interval, as needed for the
next step.
-/

namespace Voronoi.WeakOrder

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Sketch β h}

def Joined (o : Sketch β h) (v w : α → β) (T : Finset α) (x y : β) :=
  ∀ ⦃t⦄, t ∈ T → o.r (v t) < o.r x → o.r y < o.r (w t) → sign o v w t x = sign o v w t y

structure Pair (o : Sketch β h) (v w : α → β) (T : Finset α) (e f : α) : Prop where
  ends : e = f ∨ (o.r (v f) < o.r (v e) ∧ o.r (w f) < o.r (w e))
  inner : o.r (v e) < o.r (w f)
  link : Joined o v w T (v e) (w f)

theorem Pair.reverse (q : Pair o v w T e f) : Pair o.rev w v T f e := by
  refine ⟨q.ends.imp Eq.symm (fun b => ⟨o.rev_lt.mpr b.2,o.rev_lt.mpr b.1⟩),
    o.rev_lt.mpr q.inner,?_⟩
  intro t m l r
  exact (q.link m (o.rev_lt.mp r) (o.rev_lt.mp l)).symm

theorem Pair.outer (p : Pair o v w T e f) (d : Order o v w S T τ)
    (m : e ∈ S) (n : f ∈ S) : Joined o v w T (v f) (w e) := by
  rcases p.ends with g|⟨a,b⟩
  · subst f
    exact p.link
  intro t u l r
  have x := l.trans a
  have y := b.trans r
  exact ((d.test u (d.sub n)).1 l (d.up (d.sub n)) y).trans
    ((p.link u x y).symm.trans ((d.test u (d.sub m)).1 x (d.up (d.sub m)) r))

theorem Order.initial (d : Order o v w S T τ) (m : e ∈ S) : Pair o v w T e e :=
  ⟨.inl rfl,d.up (d.sub m),fun _ u a b => (d.test u (d.sub m)).1 a (d.up (d.sub m)) b⟩

/-- A longer edge at the left endpoint of f must overtake e. -/
theorem Pair.overtake (p : Pair o v w T e f) (d : Order o v w S T τ)
    (m : e ∈ S) (n : f ∈ S) (k : z ∈ S) (eq : v f = v z)
    (rise : o.r (w f) < o.r (w z)) : o.r (w e) < o.r (w z) := by
  rcases p.ends with g|⟨a,_⟩
  · exact g.symm ▸ rise
  have l : o.r (v z) < o.r (v e) := eq ▸ a
  have diff := (p.link (d.sub k) l rise).trans (d.atWest n k (congrArg o.r eq) rise)
  rcases lt_trichotomy (o.r (w e)) (o.r (w z)) with t|t|t
  · exact t
  · have u := d.atEast m k t l
    exact absurd (u.symm.trans diff) (by cases τ <;> decide)
  obtain ⟨x,xt,b,c,s⟩ := d.west k
  have j := rise.trans_eq (congrArg o.r b.symm)
  have p' := p.link xt (c.trans l) j
  have u := (d.test xt (d.sub n)).1 (c.trans_eq (congrArg o.r eq.symm)) (d.up (d.sub n)) j
  change sign o v w x (v f) = sign o v w x (w f) at u
  rw [eq,s] at u
  have same := p'.trans u.symm
  have first := (d.test (d.sub k) (d.sub m)).2 l (p.inner.trans rise) t
  have last := (d.test xt (d.sub m)).2 (c.trans l) (p.inner.trans j)
    ((congrArg o.r b).trans_lt t)
  change sign o v w z (v e) ≠ sign o v w e (w z) at first
  change sign o v w x (v e) ≠ sign o v w e (w x) at last
  rw [diff] at first
  rw [same,b] at last
  exact (first (Bool.eq_not_of_ne last.symm).symm).elim

end
end Voronoi.WeakOrder
