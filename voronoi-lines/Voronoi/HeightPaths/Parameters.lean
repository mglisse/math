import Voronoi.HeightPaths.Return
import Voronoi.Exponent.TwoLists

/-!
# A bounded formula for the windows and the height of the center
-/

namespace Voronoi.HeightPaths

open Finset Exponent Exponent.Mixed CenterSlice Log
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}
variable {n m q b₀ d : ℕ} {S : Set E}

open Set RealAlgebra RealAlgebra.Context

structure Params (n : ℕ) extends Sides n where
  f : Frame R3
  a : ℝ
  b : ℝ
  c : ℝ
  h : Roof

namespace Params

variable {W R : Type*} [CommRing R] {D : Context (Params n) W R}
variable {X : Params n → W → R3} {h : Params n → W → ℝ}

def rise (v : Params n) (x : R3) := inner ℝ x v.f.N
def holds (v : Params n) := Window v.A v.B v.i v.j v.f v.a v.b v.c v.h

theorem test_formula (p : D.vector X) (t : D.scalar h) :
    D.formula (fun v w => v.holds (X v w) ∧ v.rise (X v w) = h v w) := by
  have first := p.foot (fun v => v.A v.i)
  have last := p.foot (fun v => v.B v.j)
  have l := first (fun v => v.f.e)
  have r := last (fun v => v.f.e)
  have a := D.scalar_const (fun v => v.a)
  have b := D.scalar_const (fun v => v.b)
  have c := D.scalar_const (fun v => v.c)
  have base := D.scalar_const (fun v => v.h.base)
  have slope := D.scalar_const (fun v => v.h.slope)
  have g := base.add (slope.mul (l.sub a))
  have z := base.add (slope.mul (r.neg.sub a.neg))
  have hi := (g.lt (p (fun v => v.f.N))).and (z.lt (p (fun v => v.f.N)))
  have low := ((first (fun v => v.f.N)).lt g).and (((last (fun v => v.f.N)).lt z).and hi)
  have caps := (l.lt b).and ((r.neg.lt c).and low)
  have cut := (a.lt l).and ((r.lt a).and caps)
  have win := p.sides (fun v => v.toSides)
  refine ((win.and cut).and ((p (fun v => v.f.N)).eq t)).congr ?_
  intro v w
  constructor
  · rintro ⟨⟨g,i,j,x,y,s,r,d,o⟩,e⟩
    exact ⟨⟨g,i,j,x,y,s,r,d,o⟩,e⟩
  · rintro ⟨g,e⟩
    exact ⟨⟨g.win,g.left,g.right,g.leftCap,g.rightCap,g.lowLeft,g.lowRight,
      g.highLeft,g.highRight⟩,e⟩

end Params

end
end Voronoi.HeightPaths
