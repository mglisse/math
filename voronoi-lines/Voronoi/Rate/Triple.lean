import Voronoi.Rate.Tower

/-!
# Projecting a list by inspecting triples of constraints
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


namespace Tower

variable (D : Tower W) (s : Finset (D.R A)[X]) (p : I → A)
variable {v w : W} {i j : I}

/-- Each parameter gives a univariate sign condition. We retain all
derivative signs so that the condition defines an interval. -/
def agreeAt (v : W) (x : ℝ) (w : W) (y : ℝ) (i : I) :=
  D.next.same (enrich s) (p i) (v,x) (w,y)

def controls (v : W) (x : ℝ) (i j : I) :=
  ∀ y, D.agreeAt s p v x v y i → D.agreeAt s p v x v y j →
    ∀ k, D.agreeAt s p v x v y k

theorem controlling [Fintype I] [Nonempty I] (v : W) (x : ℝ) :
    ∃ i j, D.controls s p v x i j :=
  tight_signs s (fun i => (D.ctx A).read (p i) v) x

noncomputable def listed := D.next.triple (enrich s)
noncomputable def basis := (control (D.listed s)).choose ∪ tests (D.listed s)

def data3 (p : I → A) (e : I × I × I) := (p e.1,p e.2.1,p e.2.2)

def ready (v w : W) := ∀ e, D.same (D.basis s) (data3 p e) v w

variable {D s p}

theorem ready.symm (h : D.ready s p v w) : D.ready s p w v :=
  fun e => Agrees.symm (h e)

theorem ready.one (h : D.ready s p v w) (i j k : I) (x : ℝ) :
    ∃ y, D.agreeAt s p v x w y i ∧ D.agreeAt s p v x w y j ∧ D.agreeAt s p v x w y k := by
  have act := (control (D.listed s)).choose_spec (Agrees.left (h (i,j,k)))
  obtain ⟨y,e⟩ := act.2 x
  exact ⟨y,(D.next.triple_iff (a:=p i) (b:=p j) (c:=p k) (w:=(v,x)) (v:=(w,y))
    (enrich s)).mp e⟩

/-- At another base point preserving the triple tests, matching just
the controlling pair still suffices. Pull back one triple at a time. -/
theorem controls.extend (f : D.controls s p v x i j) (h : D.ready s p v w)
    (a : D.agreeAt s p v x w y i) (b : D.agreeAt s p v x w y j) :
    ∀ k, D.agreeAt s p v x w y k := by
  intro k
  obtain ⟨z,u,r,t⟩ := h.symm.one i j k y
  exact Agrees.trans (f z (Agrees.trans a u) (Agrees.trans b r) k) (Agrees.symm t)

variable [Fintype I] [Nonempty I]

theorem ready.all (h : D.ready s p v w) (x : ℝ) :
    ∃ y, ∀ i, D.agreeAt s p v x w y i := by
  obtain ⟨i,j,f⟩ := D.controlling s p v x
  obtain ⟨y,a,b,_⟩ := h.one i j j x
  exact ⟨y,f.extend h a b⟩

theorem section_on {V : Set W} (h : ∀ w ∈ V, D.ready s p v w) (x : ℝ) :
    ∃ Y : W → ℝ, ContinuousOn Y V ∧ ∀ w ∈ V, ∀ i, D.agreeAt s p v x w (Y w) i := by
  obtain ⟨i,j,f⟩ := D.controlling s p v x
  obtain ⟨Y,c,q⟩ := RealAlgebra.select (s:=D.listed s) (D.cont (p i,p j,p j) V)
    (σ:=(D.ctx _).read (p i,p j,p j) v) (fun w m => Agrees.right (h w m (i,j,j))) x
  refine ⟨Y,c,?_⟩
  intro w m
  have r := (D.next.triple_iff (a:=p i) (b:=p j) (c:=p j) (w:=(v,x)) (v:=(w,Y w))
    (enrich s)).mp (q w m)
  exact f.extend (h w m) r.1 r.2.1

end Tower

end Voronoi.Rate
