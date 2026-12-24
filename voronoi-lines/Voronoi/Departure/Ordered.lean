import Voronoi.Departure.Reference

/-!
# The graph bound in one angular frame
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

def spanSize := needBoth rowSize
def spanCost := 2*lists spanSize rowSize + 2*lists spanSize (levels rowSize)

theorem Book.Valid.ordered [LinearOrder ι] {B : Book ι spanSize}
    (g : B.Valid) (size : B.V.card ≤ m) :
    Counts B.Up (spanCost * (density m * B.V.card)) := by
  have ref := g.refs size
  have other := g.turn.refs size
  have rest := both g (steps_left B) (steps_right B) le_rfl size
  rw [spanCost,add_mul,mul_assoc,mul_assoc,two_mul,two_mul]
  refine ((ref.add other.swap).add rest).sub ?_
  intro c b e
  by_cases a : Reference B c b
  · exact .inl (.inl a)
  by_cases r : Reference B.turn b c
  · exact .inl (.inr r)
  exact .inr ⟨e,a,r⟩

namespace Book

def swap (B : Book ι n) : Book ι n :=
  ⟨B.V,B.L,B.Z,B.f,B.lo,B.hi,fun k i j => B.X k j i,fun k i j => B.width k j i,B.route,B.η,B.gain⟩

theorem Valid.swap (g : B.Valid) : B.swap.Valid :=
  ⟨g.spans,g.top,g.base,g.same,g.dir,g.pos,g.small,g.cap,g.tilt,g.room,g.growth,g.allow,g.flat⟩

theorem Contact.swap (h : B.Contact u i X w t x r) : B.swap.Contact u i X w t x r :=
  ⟨h.ray,h.narrow,h.lower,h.upper,h.scale,h.travel⟩

theorem Visit.swap (v : B.Visit u i j) : B.swap.Visit u j i := by
  obtain ⟨_,_,_,a⟩ := v.left
  obtain ⟨_,_,_,b⟩ := v.right
  refine ⟨v.pos,(B.len_flip i j).symm ▸ v.size,⟨_,_,_,b.swap⟩,⟨_,_,_,a.swap⟩,?_,v.tie.symm,?_⟩
  · rw [norm_sub_rev]
    exact v.chord
  · intro l m j i
    exact (v.strict m i j).trans_eq v.tie.symm

theorem Edge.swap (h : B.Edge i j) : B.swap.Edge j i :=
  ⟨h.last,h.first,(B.len_flip i j).symm ▸ h.pos,B.route.flip h.allowed,fun _ => (h.visit _).swap⟩

variable {q C : ℕ}

def UpOn (B : Book ι n) (big : 2*q+1 ≤ n) (i j : ι) :=
  ∃ d, (B.sub (half big d)).Up i j

theorem Valid.ups [LinearOrder ι] (g : B.Valid) (big : 2*q+1 ≤ n)
    (size : B.V.card ≤ m)
    (bound : ∀ {A : Book ι q}, A.Valid → A.V.card ≤ m → Counts A.Up (C * (density m * A.V.card))) :
    Counts (B.UpOn big) (2 * (C * (density m * B.V.card))) := by
  rw [← Fintype.card_bool]
  exact Counts.family (R:=fun d => (B.sub (half big d)).Up)
    (fun d => bound (g.sub (half big d)) size)

theorem Valid.pick (g : B.Valid) (big : 2*q+1 ≤ n)
    (edge : B.Edge i j) : B.UpOn big i j ∨ B.swap.UpOn big j i := by
  rcases le_total (B.order (middle big) i) (B.order (middle big) j) with l|l
  · obtain ⟨s,w⟩ := AngularCount.persists g.affine big l
    exact .inl ⟨s,edge.sub _,w⟩
  · obtain ⟨s,w⟩ := AngularCount.persists g.affine big l
    exact .inr ⟨s,edge.swap.sub _,w⟩

end Book

def frameSize := 2*spanSize+1
def frameCost (m : ℕ) := 4*spanCost*density m

theorem Book.Valid.count [LinearOrder ι] (g : B.Valid) (big : frameSize ≤ n)
    (size : B.V.card ≤ m) : Counts B.Edge (frameCost m * B.V.card) := by
  rw [frameCost,mul_assoc,mul_assoc,show (4:ℕ) = 2+2 by decide,add_mul]
  exact ((g.ups (q:=spanSize) (C:=spanCost) big size Book.Valid.ordered).add
    (g.swap.ups (q:=spanSize) (C:=spanCost) big size Book.Valid.ordered).swap).sub fun _ _ e => g.pick big e

end
end Voronoi.Departure
