import Voronoi.Compression.Growth

/-!
# The interval at the outer endpoint measures the next width
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

variable {c : Stamp h}

theorem separate_spans (s : Rules V S P p h M) (l : Turn V S P a e f g) (t : i < h)
    (x : high p a i e) (y : high p (!a) (i+1) f) (z : high p a i g) :
    span p a i e + span p a i f < span p (!a) i e := by
  have y' : p a (i+1) f < p (!a) (i+1) f := by simpa [high] using y
  have mid := ((s.cross l i t).trans z).trans_eq (s.same l.middle l.last a l.two i t.le).symm
  have u := s.same l.first l.middle _ l.one (i+1) t
  have e₀ := span_add s l.first t a
  have f₀ := span_add s l.middle t a
  have g₀ := span_add s l.first t (!a)
  unfold high at x
  omega

theorem Rich.short (u : Rich V h M c) (x : stamp h p e = c)
    (b : high p a i e) (t : i < h) : 2*span p a i e ≤ span p (!a) i e := by
  obtain ⟨S,T,P,q,w,s,v⟩ := u (!a)
  obtain ⟨d,m,f,n,o⟩ := w.pair
  obtain ⟨g,l⟩ := w.rear m n o
  rw [Bool.not_not] at l
  have same (z) (m : z ∈ S) : high q a i z := ((imitate x (v z m)).sign t.le).mp b
  have y := u.alternate (v _ l.middle) t (same _ l.middle)
  have size := separate_spans s l t (same _ l.first) y (same _ l.last)
  by_contra bad
  have large (z) (m : z ∈ S) : ¬2*span q a i z ≤ span q (!a) i z :=
    mt ((imitate x (v z m)).short t.le).mpr bad
  have b₁ := large _ l.first
  have b₂ := large _ l.middle
  have eq := span_same s l.first l.middle l.one t
  omega

/-- At the outer endpoint the span is larger than the next width
and smaller than three times that width. -/
theorem Rich.comparable (u : Rich V h M c) (up : Uphill α h c) (x : stamp h p e = c)
    (s : Rules V S P p h M) (m : e ∈ S) (b : high p (!a) i e) (t : i+2 ≤ h) :
    width p (i+1) e < span p a i e ∧ span p a i e < 3*width p (i+1) e := by
  have l : i < h := by omega
  have d := u.fast up x t
  have y := u.alternate x l b
  have z := u.short x b l
  have e₀ := b.gap
  rw [Bool.not_not] at y z e₀
  have e₁ := y.gap
  have e₂ := span_add s m l a
  have e₃ := span_add s m l (!a)
  have inc := s.grow m (!a) i l
  omega

end
end Voronoi.Compression
