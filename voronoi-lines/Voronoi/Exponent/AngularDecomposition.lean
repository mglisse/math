import Voronoi.Exponent.BalancedChoice

/-!
# The angular decomposition for arbitrary bounded lists
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

structure AngularData (n : ℕ) extends Single n where
  f : Frame R3
  ε : ℝ

def AngularData.pred (a : AngularData n) := Angular.Point a.f a.V a.L a.i a.j a.ε

theorem angular_formula (t : D.scalar f) (r : D.scalar g)
    {h : A → W → ℝ} (x : D.scalar h) (s : A → AngularData n) :
    D.formula (fun a z => (s a).pred (f a z) (g a z) (h a z)) := by
  have ε := D.scalar_const (fun a => (s a).ε)
  have bound := (ε.mul r).mul t
  have left := (D.scalar_const (fun a => ‖((s a).L (s a).i).p‖)).le bound
  have right := (D.scalar_const (fun a => ‖((s a).L (s a).j).p‖)).le bound
  have X : D.vector (fun a z => g a z • (s a).f.V (f a z) (h a z)) :=
    (((D.vector_const (fun a => (s a).f.N)).add
      ((D.vector_const (fun a => (s a).f.T)).smul t)).add
      ((D.vector_const (fun a => (s a).f.e)).smul x)).smul r
  have eq := (X.score (fun a => (s a).L (s a).j)).eq (X.score (fun a => (s a).L (s a).i))
  have win := strict (D:=D) (ι:=fun a => (s a).ι)
    (fun a => (s a).V) (fun a => (s a).small)
    (fun a => (s a).i) (fun a => (s a).j)
    (fun a i z => Angular.slice (s a).f ((s a).L i) (g a z) (f a z) (h a z))
    (fun i => X.score (fun a => (s a).L (i a)))
  refine (r.pos.and ((x.abs_le (ε.mul t)).and
    ((left.and right).and (eq.and win)))).congr ?_
  intro a z
  exact ⟨fun ⟨p,h,⟨l,r⟩,e,g⟩ => ⟨p,h,by rintro i (rfl|rfl); exact l; exact r,e,g⟩,
    fun h => ⟨h.pos,h.width,⟨h.off _ (.inl rfl),h.off _ (.inr rfl)⟩,h.tie,h.strict⟩⟩

theorem point_formula (n : ℕ) :
    (line (AngularData n)).next.next.formula
      (fun a z => a.pred z.1.1 z.1.2 z.2) :=
  angular_formula (scalar_line (AngularData n)).lift.lift (line _).last.lift
    (line _).next.last id

theorem angular (q : ℕ) : Nonempty (Angular.Decomposition R3 q) := by
  obtain ⟨m,one,step⟩ := balanced_choice (P:=AngularData.pred) (point_formula (9*q+6))
    (fun _ _ _ _ h => h.pos)
  refine ⟨m,one,m,?_⟩
  intro ι V small f L i j ε _
  exact step ⟨⟨ι,V,small,L,i,j⟩,f,ε⟩

end Voronoi.RealAlgebra.Context
