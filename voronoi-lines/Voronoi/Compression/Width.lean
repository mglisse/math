import Voronoi.Compression.Slice

/-!
# Widths of an edge and its two consecutive intervals
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

def high (p : Track α) (a : Bool) (i : ℕ) (e : α) := p (!a) i e < p a i e

def width (p : Track α) (i : ℕ) (e : α) :=
  p false i e - p true i e + (p true i e - p false i e)

def span (p : Track α) (a : Bool) (i : ℕ) (e : α) := p a (i+1) e - p a i e

theorem high.side (q : high p a i e) : ¬high p (!a) i e := by
  simp only [high,Bool.not_not] at *
  exact q.not_gt

theorem high.gap (q : high p a i e) : p (!a) i e + width p i e = p a i e := by
  cases a <;> simp only [width,high,Bool.not_false,Bool.not_true] at * <;> omega

theorem high.pos (q : high p a i e) : 0 < width p i e := by
  have u := q.gap
  unfold high at q; omega

theorem back_width (s : Rules V S P p (2*H) M) (m : e ∈ S) (l : i ≤ H) :
    width (back H M p) i e = width p (H-i) e := by
  have a := s.cap m true (H-i) (by omega)
  have b := s.cap m false (H-i) (by omega)
  unfold width back; omega

theorem span_add (s : Rules V S P p h M) (m : e ∈ S) (l : i < h) (a : Bool) :
    p a i e + span p a i e = p a (i+1) e :=
  Nat.add_sub_of_le (s.grow m a _ l).le

theorem span_bound (s : Rules V S P p h M) (m : e ∈ S) (l : i < h) (a : Bool) :
    span p a i e ≤ M := (Nat.sub_le ..).trans (s.cap m _ _ l)

theorem span_same (s : Rules V S P p h M) (m : e ∈ S) (n : f ∈ S)
    (u : V a e = V a f) (l : i < h) : span p a i e = span p a i f := by
  rw [span,span,s.same m n _ u _ l.le,s.same m n _ u _ l]

end
end Voronoi.Compression
