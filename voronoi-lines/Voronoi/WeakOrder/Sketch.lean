import Voronoi.Fast
import Voronoi.Reach.Basic

/-!
# Slice data with repeated lines

A rank may occur many times. A side reading is constant on a
rank class in its third argument only. The first two arguments
select an actual edge, including its choice of chord.
-/

namespace Voronoi.WeakOrder

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section


structure Sketch (α : Type) (h : ℕ) where
  r : α → ℕ
  cap : ∀ i, r i < 2^h
  side : α → α → α → Bool
  same : ∀ ⦃u v⦄, r u = r v → ∀ x y, side x y u = side x y v

namespace Sketch

variable {α : Type} {h : ℕ} {x y : α}

/-- Ordinary slices are a special case. -/
def ofScene (o : Scene α h) : Sketch α h where
  r := o.r
  cap := o.cap
  side := o.side
  same := fun _ _ e a b => congrArg (o.side a b) (o.inj e)

def check (o : Sketch α h) (a b c d : α) : Prop :=
  (o.r a < o.r c → o.r c < o.r d → o.r d < o.r b → o.side a b c = o.side a b d) ∧
  (o.r a < o.r c → o.r c < o.r b → o.r b < o.r d → o.side a b c ≠ o.side c d b)

def rev (o : Sketch α h) : Sketch α h where
  r x := 2^h-1-o.r x
  cap x := by have := o.cap x; omega
  side a b := o.side b a
  same := by
    intro x y g a b
    refine o.same ?_ b a
    have := o.cap x
    have := o.cap y
    omega

theorem rev_lt (o : Sketch α h) : o.rev.r x < o.rev.r y ↔ o.r y < o.r x := by
  have := o.cap x
  have := o.cap y
  simp only [rev]
  omega

theorem rev_ne (o : Sketch α h) (e : o.r x ≠ o.r y) : o.rev.r x ≠ o.rev.r y := by
  have := o.cap x
  have := o.cap y
  simp only [rev]
  omega

theorem rev_check (o : Sketch α h) (a b c d : α) (f : o.check b a d c)
    (g : o.check d c b a) : o.rev.check a b c d := by
  simp only [check,rev_lt]
  exact ⟨fun ac cd db => (f.1 db cd ac).symm,fun ac cb bd => (g.2 bd cb ac).symm⟩

end Sketch

end
end Voronoi.WeakOrder
