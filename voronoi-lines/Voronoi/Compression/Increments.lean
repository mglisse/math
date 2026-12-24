import Voronoi.Compression.Stars

/-!
# Alternation and the two width increments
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

theorem imitate (x : stamp h p e = c) (y : stamp h q f = c) : alike h p e q f :=
  x.trans y.symm

theorem Rich.different (u : Rich V h M c) (x : stamp h p e = c) (t : i ≤ h) :
    high p a i e ∨ high p (!a) i e := by
  obtain ⟨S,T,P,q,w,s,v⟩ := u (!a)
  obtain ⟨f,m,g,n,l⟩ := w.pair
  by_contra! h
  have eq (z) (b : z ∈ S) : q a i z = q (!a) i z := by
    have e₁ := mt ((imitate x (v z b)).sign (a:=a) t).mpr h.1
    have e₂ := mt ((imitate x (v z b)).sign (a:=!a) t).mpr h.2
    simp only [high,Bool.not_not] at e₁ e₂
    omega
  have y := s.same (w.sub m) (w.sub n) _ (w.center m n) i t
  have p := s.order (w.sub m) (w.sub n) a (w.center m n) l i t
  rw [eq f (w.sub m),eq g (w.sub n),y] at p
  exact p.false

theorem reverse_side (s : Rules V S P p h M) (l : Turn V S P a e f g) (t : i < h)
    (b : high p a i g) : high p (!a) (i+1) e := by
  have z := s.cross l i t
  have r := s.interlace l.middle a i t
  rw [s.same l.middle l.last _ l.two i t.le,← s.same l.first l.middle _ l.one _ t] at r
  rw [high,Bool.not_not]
  exact (z.trans b).trans r

theorem Rich.alternate (u : Rich V h M c) (x : stamp h p e = c) (t : i < h)
    (b : high p a i e) : high p (!a) (i+1) e := by
  obtain ⟨S,T,P,q,w,s,v⟩ := u a
  obtain ⟨y,f,g,l⟩ := w.walk
  exact ((imitate x (v y l.first)).sign t).mpr
    (reverse_side s l t (((imitate x (v g l.last)).sign t.le).mp b))

/-- The gap at the first corner controls the width at the opposite edge. -/
theorem first_increment (s : Rules V S P p h M) (l : Turn V S P a e f g) (t : i < h)
    (x : high p (!a) (i+1) e) (y : high p (!a) (i+1) f) (z : high p a i g) :
    width p (i+1) f + width p i g < width p (i+1) e := by
  have u := s.cross l i t
  have v := s.same l.first l.middle _ l.one (i+1) t
  have w := s.same l.middle l.last _ l.two (i+1) t
  have d := s.grow l.last a i t
  have e₀ := x.gap
  have f₀ := y.gap
  have g₀ := z.gap
  rw [Bool.not_not] at e₀ f₀
  omega

theorem last_increment (s : Rules V S P p h M) (l : Turn V S P a e f g) (t : i < h)
    (x : high p a (i+1) e) (y : high p (!a) i f) (z : high p (!a) i g) :
    width p i f + width p (i+1) e < width p i g := by
  have u := s.cross l i t
  have v := s.same l.first l.middle _ l.one i t.le
  have w := s.same l.middle l.last _ l.two i t.le
  have d := s.grow l.first (!a) i t
  have e₀ := x.gap
  have f₀ := y.gap
  have g₀ := z.gap
  rw [Bool.not_not] at f₀ g₀
  omega

end
end Voronoi.Compression
