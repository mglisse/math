import Voronoi.Alternation.Positions

/-!
# Realizing the comparison of the two arms from nonalternation
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count

def roles (v w : α → β) (a : Bool) := if a then w else v

def tint (B : Measure β h) (v w : α → β) (e : α) := B.gap (v e) (w e)

def tip (B : Measure β h) (v w : α → β) (a : Bool) (e : α) :=
  if a then -(B.R (w e)).l else (B.L (v e)).r

def spot (p : α → ℝ) (a : Bool) (e : α) := if a then -p e else p e

theorem longer (r : Cross B (v e) (w e))
    (x : tip B v w a e < tip B v w a f)
    (y : tip B v w (!a) e ≤ tip B v w (!a) f) : tint B v w e < tint B v w f := by
  have t := B.rank_lt (B.right (w e)).1 (B.left (v e)).2 r.overlap
  unfold tint Measure.gap
  cases a
  · have l : (B.L (v e)).r < (B.L (v f)).r := x
    have d : (B.R (w f)).l ≤ (B.R (w e)).l := neg_le_neg_iff.mp y
    have p := B.rank_lt (B.left _).2 (B.left _).2 l
    have q := B.rank_le (B.right _).1 (B.right _).1 d
    omega
  · have l : (B.R (w f)).l < (B.R (w e)).l := neg_lt_neg_iff.mp x
    have d : (B.L (v e)).r ≤ (B.L (v f)).r := y
    have p := B.rank_lt (B.right _).1 (B.right _).1 l
    have q := B.rank_le (B.left _).2 (B.left _).2 d
    omega

/-- The extra constraint on three positions follows by taking
a reference after the second vertex. In the reflected order this is
the first reference. -/
theorem beyond (u : Fit B v w S T p)
    (r : Cross B (v g) (w g)) (me : e ∈ S) (mf : f ∈ S) (mx : x ∈ S)
    (ne : roles v w (!a) e ≠ roles v w (!a) f)
    (eg : roles v w (!a) e = roles v w (!a) g)
    (fx : roles v w (!a) f = roles v w (!a) x)
    (l : spot p a f < spot p a e) (t : spot p a e < spot p a x) :
    tip B v w a g < spot p a x := by
  cases a
  · have a := u.right.rev.before u.sub me mf mx ne fx.symm (neg_lt_neg t) (neg_lt_neg l)
    have b : (B.R (w e)).r ≤ p x := neg_le_neg_iff.mp a
    rw [show w e = w g from eg] at b
    exact r.finish.trans_le b
  · have a := u.left.before u.sub me mf mx ne fx.symm (neg_lt_neg_iff.mp t) (neg_lt_neg_iff.mp l)
    rw [show v e = v g from eg] at a
    exact neg_lt_neg (a.trans_lt r.start)

end
end Voronoi.Alternation
