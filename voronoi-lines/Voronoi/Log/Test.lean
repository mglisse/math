import Voronoi.Log.Rising
import Voronoi.Log.Motion
import Voronoi.Exponent.SingleTests

/-!
# A bounded list of polynomial tests for a prescribed interpolated height
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
namespace Gate

structure Test (n : ℕ) extends RealAlgebra.Context.Signed n where
  G : Gate R3

namespace Test

open Set RealAlgebra RealAlgebra.Context
open scoped RealInnerProductSpace
variable {W R : Type*} [CommRing R] {D : Context (Test n) W R}
variable {X : Test n → W → R3} {h : Test n → W → ℝ}

noncomputable def rise (a : Test n) := a.G.level (a.L a.i) (a.L a.j)
def holds (a : Test n) := a.G.Visit a.L a.V a.b a.i a.j

def blend (G : Gate R3) (P Q : R3) (h u : ℝ) :=
  G.dist (Gate.point P Q u) = 0 ∧
    (1-u)*‖P‖^2 + u*‖Q‖^2 = h ∧ inner ℝ (Gate.point P Q u-G.O) G.f.N ≤ 0

theorem blend_formula {P Q : Test n → W → R3} {u : Test n → W → ℝ}
    (l : D.vector P) (r : D.vector Q) (t : D.scalar h) (s : D.scalar u) :
    D.formula (fun a w => blend a.G (P a w) (Q a w) (h a w) (u a w)) := by
  have v := (D.scalar_real 1).sub s
  have p := ((l.smul v).add (r.smul s)).sub (D.vector_const (fun a => a.G.O))
  exact (p (fun a => a.G.f.e)).zero.and
    ((((v.mul l.square).add (s.mul r.square)).eq t).and
    ((p (fun a => a.G.f.N)).le (D.scalar_real 0)))

theorem test_formula (p : D.vector X) (t : D.scalar h) :
    D.formula (fun a w => a.holds (X a w) ∧ a.rise (X a w) = h a w) := by
  have first := p.foot (fun a => a.L a.i)
  have last := p.foot (fun a => a.L a.j)
  have l := (first.sub (D.vector_const (fun a => a.G.O))) (fun a => a.G.f.e)
  have r := (last.sub (D.vector_const (fun a => a.G.O))) (fun a => a.G.f.e)
  have eq : D.formula (fun a w => ∃ u,
      blend a.G ((a.L a.i).foot (X a w)) ((a.L a.j).foot (X a w)) (h a w) u) := by
    apply formula.exists_real
    exact blend_formula first.lift last.lift t.lift D.last
  have win := p.signed (fun a => a.V) (fun a => a.small)
    (fun a => a.i) (fun a => a.j) (fun a => a.L) (fun a => a.b)
  have o := D.scalar_real 0
  have two := D.scalar_real 2
  have low := D.scalar_const (fun a => a.G.low)
  have base := ((two.mul (p (fun a => a.G.O))).sub
    (two.mul (p.score (fun a => a.L a.i)))).le low
  refine (win.and ((o.lt l).and ((r.lt o).and (base.and ((low.lt t).and eq))))).congr ?_
  intro a w
  constructor
  · rintro ⟨m,pos,neg,b,high,u,c,lev,pole⟩
    have d : a.G.Cuts ((a.L a.i).foot (X a w)) ((a.L a.j).foot (X a w)) := ⟨pos,neg⟩
    have e := d.only c
    subst u
    exact ⟨⟨m,d,b,high.trans_eq lev.symm,pole⟩,lev⟩
  · rintro ⟨m,lev⟩
    exact ⟨m.toWin,m.cuts.pos,m.cuts.neg,m.base,m.high.trans_eq lev,
      _,m.cuts.at_zero,lev,m.avoids⟩

/-- Record the interpolated height first, followed by the three coordinates
of the witness. The defining equality forces the height to equal the
actual height along the full path. -/
theorem bound (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : Test n, ∃ tag : R3 → Fin m, ∀ x y, a.holds x →
      tag x = tag y → a.rise x ≤ a.rise y → Climb {z | a.holds z} a.rise x y := by
  let V := ((ℝ × ℝ) × ℝ) × ℝ
  let F (z : V) := Context.point z.1.1.2 z.1.2 z.2
  let d (z : V) := z.1.1.1
  let P (a : Test n) (z : V) := a.holds (F z) ∧ a.rise (F z) = d z
  have p : (line (Test n)).next.next.next.formula P :=
    test_formula (line (Test n)).last_space (scalar_line _).lift.lift.lift
  obtain ⟨m,pos,k⟩ := (Rising.first (Test n)).next.next.next.bound p
  refine ⟨m,pos,?_⟩
  intro a
  let c (x : R3) : V := (((a.rise x,inner ℝ x Frame.euclidean.N),inner ℝ x Frame.euclidean.T),
    inner ℝ x Frame.euclidean.e)
  have eq (x) : F (c x) = x := (Frame.euclidean.split x).symm
  have cont : Continuous F := by unfold F Context.point; fun_prop
  obtain ⟨t,h⟩ := k a
  refine ⟨t ∘ c,?_⟩
  intro x y g e le
  have base : P a (c x) := by unfold P; rw [eq]; exact ⟨g,rfl⟩
  have curve : Climb {z | P a z} d (c x) (c y) := h _ _ base e le
  have res : Climb {z | a.holds z} a.rise (F (c x)) (F (c y)) :=
    curve.map cont.continuousOn (fun _ m => m.1) (fun _ m => m.2)
  rwa [eq,eq] at res

end Test

def Codes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) :=
  ∀ {α : Type} (G : Gate E) (A : α → Site E) (V : Finset α), V.card ≤ 8 →
  ∀ (s : α → Bool) (i j : α), ∃ tag : E → Fin m, ∀ x y, G.Visit A V s i j x →
    tag x = tag y → G.level (A i) (A j) x ≤ G.level (A i) (A j) y →
    Climb {z | G.Visit A V s i j z} (G.level (A i) (A j)) x y

theorem codes : ∃ m, Codes R3 m := by
  obtain ⟨m,_,p⟩ := Test.bound 8
  exact ⟨m,fun {α} G A V small s i j => p ⟨⟨⟨α,V,small,A,i,j⟩,s⟩,G⟩⟩

end Gate

end Voronoi.Log
