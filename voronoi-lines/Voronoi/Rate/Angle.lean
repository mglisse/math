import Voronoi.Rate.Graphs
import Voronoi.Exponent.AngularDecomposition

/-!
# Angular cuts with a fixed comparison factor
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}

open Context Exponent Exponent.Nearest

variable {q l : ℕ}

abbrev AngleData := Σ n, AngularData n
abbrev AngleData.pred (a : AngleData) := a.2.pred

theorem angle_formula : Tower.axis.next.next.uniform Sigma.fst
    (fun a : AngleData => fun w => a.pred w.1.1 w.1.2 w.2) := by
  let D := (line AngleData).next.next
  have t := (scalar_line AngleData).lift.lift
  have r := (line AngleData).last.lift
  have x := (line AngleData).next.last
  have ε := D.scalar_const (fun a => a.2.ε)
  have bound := (ε.mul r).mul t
  have left := (D.scalar_const (fun a => ‖(a.2.L a.2.i).p‖)).le bound
  have right := (D.scalar_const (fun a => ‖(a.2.L a.2.j).p‖)).le bound
  have X : D.vector (fun a z => z.1.2 • a.2.f.V z.1.1 z.2) :=
    (((D.vector_const (fun a => a.2.f.N)).add
      ((D.vector_const (fun a => a.2.f.T)).smul t)).add
      ((D.vector_const (fun a => a.2.f.e)).smul x)).smul r
  have eq := (X.score (fun a => a.2.L a.2.j)).eq (X.score (fun a => a.2.L a.2.i))
  have win := Tower.axis.next.next.strict_scores (ι:=fun a => a.2.ι) (b:=Sigma.fst)
    X (fun a => a.2.V) (fun a => a.2.small)
    (fun a => a.2.i) (fun a => a.2.j) (fun a => a.2.L)
  refine ((Tower.axis.next.next.basic Sigma.fst (r.pos.and ((x.abs_le (ε.mul t)).and
    ((left.and right).and eq)))).and win).congr ?_
  intro a z
  exact ⟨fun ⟨⟨p,h,⟨l,r⟩,e⟩,g⟩ => ⟨p,h,by rintro i (rfl|rfl); exact l; exact r,e,g⟩,
    fun h => ⟨⟨h.pos,h.width,⟨h.off _ (.inl rfl),h.off _ (.inr rfl)⟩,h.tie⟩,h.strict⟩⟩

theorem angle_cost : ∃ B k : ℕ, ∀ q : ℕ, ∃ d : Angular.Decomposition R3 q,
    d.m = B ∧ d.numCuts = (9*q+6+2)^k := by
  obtain ⟨m,k,one,w⟩ := Tower.uniform.balanced (P:=AngleData.pred) angle_formula
    (fun _ _ _ _ h => h.pos)
  refine ⟨m,k,fun q => ⟨⟨m,one,(9*q+6+2)^k,?_⟩,rfl,rfl⟩⟩
  intro ι V small f L i j ε _
  exact w ⟨_,⟨⟨ι,V,small,L,i,j⟩,f,ε⟩⟩


end Voronoi.Rate
