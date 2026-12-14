import Voronoi.Exponent.SingleTests

/-!
# Tests on two bounded lists of labels

Each edge has a bounded number of cuts. The union over a bounded
graph still has a uniform bound.
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

open Nearest Local

structure Sides (n : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  capL : Fintype.card I ≤ n
  capR : Fintype.card J ≤ n
  A : I → Site R3
  B : J → Site R3
  i : I
  j : J

attribute [instance] Sides.fi Sides.fj

def Sides.ofEdge {S : Sample R3} (G : TestGraph S q)
    (A : G.I → Site R3) (B : G.J → Site R3) (e : G.edge) : Sides (9*q+6) :=
  ⟨G.I,G.J,G.capL,G.capR,A,B,G.l e,G.m e⟩

theorem vector.sides (p : D.vector X) (k : A → Sides n) :
    D.formula (fun a w => Mixed.Win (k a).A (k a).B (k a).i (k a).j (X a w)) :=
  p.win (ι:=fun a => (k a).I) (β:=fun a => (k a).J)
    (fun a => (k a).capL) (fun a => (k a).capR)
    (fun a => (k a).i) (fun a => (k a).j) (fun a => (k a).A) (fun a => (k a).B)

theorem vector.scaled_sides (p : D.vector X) (k : A → Sides n) (s : A → Scale R3) :
    D.formula (fun a w => Both (s a) (k a).A (k a).B (k a).i (k a).j (X a w)) :=
  p.both (ι:=fun a => (k a).I) (β:=fun a => (k a).J) s
    (fun a => (k a).capL) (fun a => (k a).capR)
    (fun a => (k a).i) (fun a => (k a).j) (fun a => (k a).A) (fun a => (k a).B)

theorem vector.slice (p : D.vector X) (g : A → Frame R3) (O : A → R3) (η : A → ℝ)
    (r : D.scalar f) :
    D.formula (fun a w => Slice (g a) (O a) (f a w) (η a) (X a w)) := by
  have v := p.sub (D.vector_const O)
  refine (((v (fun a => (g a).T)).eq r).and
    ((v.sub ((D.vector_const (fun a => (g a).T)).smul r)).norm_le
    ((D.scalar_const η).mul r))).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.same,h.close⟩⟩

theorem few {P : A → ℝ → Prop} (d : (line A).formula P) (q : ℕ) :
    ∃ m, ∀ {S : Sample R3} (G : TestGraph S q) (f : G.edge → A),
      FewCuts G.edges (fun e => P (f e)) m := by
  obtain ⟨m,h⟩ := cuts d
  refine ⟨(9*q+6)^2*m,?_⟩
  intro S G f
  have cap : G.edges.card ≤ (9*q+6)^2 := by rw [TestGraph.edges,card_univ]; exact G.few
  obtain ⟨C,c,g⟩ := simultaneous G.edges (fun i => ConstantOff (P (f i))) cap (fun i => h (f i))
    (fun _ _ _ sub g _ _ free => g (fun t ht mem => free t ht (sub mem)))
  exact ⟨C,c,fun _ _ clear i hi x hx g₁ y hy => g i hi clear x hx y hy g₁⟩

structure Sliced (n : ℕ) extends Sides n where
  s : Scale R3
  g : Frame R3
  O : R3
  η : ℝ

def Sliced.has (a : Sliced n) (t : ℝ) :=
  ∃ X, Slice a.g a.O t a.η X ∧ Both a.s a.A a.B a.i a.j X

theorem sliced (n : ℕ) : (line (Sliced n)).formula Sliced.has := by
  unfold Sliced.has
  apply exists_space
  have x := (line (Sliced n)).last_space
  exact (x.slice (fun a => a.g) (fun a => a.O) (fun a => a.η)
    (scalar_line _).lift.lift.lift).and (x.scaled_sides (fun a => a.toSides) (fun a => a.s))

def SeparatedCuts (q m : ℕ) :=
  ∀ {S : Sample R3} (G : TestGraph S q) (s : Scale R3)
    (A : G.I → Site R3) (B : G.J → Site R3) (g : Frame R3) (O : R3) (η : ℝ),
    FewCuts G.edges (fun e t =>
      ∃ X, Slice g O t η X ∧ Both s A B (G.l e) (G.m e) X) m

theorem separated (q : ℕ) : ∃ m, SeparatedCuts q m := by
  obtain ⟨m,h⟩ := few (sliced (9*q+6)) q
  exact ⟨m,fun G s A B g O η =>
    h G fun e => ⟨Sides.ofEdge G A B e,s,g,O,η⟩⟩

theorem SeparatedCuts.at_scale {S : Sample R3} (h : SeparatedCuts q m)
    (G : TestGraph S q) (s : Scale R3) (A : G.I → Site R3) (B : G.J → Site R3)
    (le : m ≤ l) : CutBound s A B G.edges G.l G.m l := by
  intro g O n a v η
  obtain ⟨C,c,f⟩ := h G s A B g O η
  exact ⟨C,c.trans le,fun k _ z e he x hx y hy w => f _ _ z e he x hx w y hy⟩

end Voronoi.RealAlgebra.Context
