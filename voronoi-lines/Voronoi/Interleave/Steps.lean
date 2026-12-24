import Voronoi.Interleave.Reach

/-!
# Comparing one step and advancing both arms
-/

namespace Voronoi.Interleave

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Scene β h}

theorem wider (eq : v f = v z) (rise : span o v w f < span o v w z) :
    o.r (w f) < o.r (w z) := by
  unfold span at rise
  rw [eq] at rise
  omega

theorem Pair.past (p : Pair o v w T e f) (d : Order o v w S T τ)
    (m : e ∈ S) (n : f ∈ S) (k : z ∈ S) (eq : v f = v z)
    (rise : span o v w f < span o v w z) : span o v w e < span o v w z := by
  have t := p.overtake d m n k eq (wider eq rise)
  have := d.up (d.sub m)
  unfold span
  rw [← eq]
  rcases p.ends with g|⟨a,_⟩
  · subst f
    omega
  omega

theorem Pair.next (p : Pair o v w T e f) (d : Order o v w S T τ)
    (m : e ∈ S) (n : f ∈ S) (u : g ∈ S) (k : z ∈ S)
    (l : w e = w g) (r : v f = v z)
    (a : span o v w e < span o v w g) (b : span o v w f < span o v w z) :
    Pair o v w T z g := by
  have x := p.overtake d m n k r (wider r b)
  rw [← rev_span] at a
  have y := o.rev_lt.mp (p.reverse.overtake d.reverse n m u l (wider l a))
  have j := d.up (d.sub m)
  have z' : o.r (v f) ≤ o.r (v e) := p.ends.elim (fun h => h ▸ le_rfl) fun h => h.1.le
  exact ⟨.inr ⟨y.trans_eq (congrArg o.r r), (congrArg o.r l.symm).trans_lt x⟩,
    by rw [← r,← l]; exact z'.trans_lt j, by rw [← r,← l]; exact p.outer d m n⟩

abbrev length (o : Scene β h) (V : Bool → α → β) := span o (V false) (V true)

def Meeting (o : Scene β h) (V : Bool → α → β) (T : Finset α)
    (a : Bool) (e f : α) : Prop :=
  if a then Pair o (V false) (V true) T e f else Pair o (V false) (V true) T f e

theorem pass (d : Order o (V false) (V true) S T τ) (p : Meeting o V T a e f)
    (m : e ∈ S) (y : Move V S (ascend (length o V)) a f z) :
    length o V e < length o V z := by
  cases a
  · change Pair o (V false) (V true) T f e at p
    have t := p.reverse.past d.reverse m y.old y.new (show V true f = V true z from y.keep)
    rw [rev_span] at t
    exact t y.bigger
  exact Pair.past p d m y.old y.new y.keep y.bigger

theorem advance (d : Order o (V false) (V true) S T τ) (p : Meeting o V T a e f)
    (x : Move V S (ascend (length o V)) (!a) e g)
    (y : Move V S (ascend (length o V)) a f z) : Meeting o V T (!a) g z := by
  cases a
  · exact Pair.next p d y.old x.old y.new x.new y.keep x.keep y.bigger x.bigger
  exact Pair.next p d x.old y.old x.new y.new x.keep y.keep x.bigger y.bigger

end
end Voronoi.Interleave
