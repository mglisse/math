import Voronoi.Perturb.Velocity

/-!
# Uniform finite exceptional translations of a family of lines
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

open RealAlgebra RealAlgebra.Context

structure Motion (α : Type) where
  L : α → Site R3
  T : Finset α
  v : α → R3

namespace Motion

def bad (a : Motion α) (t : ℝ) (x : R3) :=
  x ∈ ties (travel a.L a.v t) a.T ∧ ¬ Compatible (travel a.L a.v t) a.T x a.v

variable {A R W : Type*} [CommRing R] {D : Context A W R}
variable {f : A → W → ℝ} {X : A → W → R3} [Fintype α]

theorem test (a : A → Motion α) (p : D.scalar f) (q : D.vector X) :
    D.formula (fun r w => bad (a r) (f r w) (X r w)) := by
  let G (i : α) (r : A) (w : W) :=
    (travel (a r).L (a r).v (f r w) i).residual (X r w)
  have g (i) : D.vector (G i) := by
    have e := q.sub ((D.vector_const (fun r => (a r).v i)).smul p)
    simp only [G,travel,translate,Site.translate_residual]
    exact e.sub (e.foot (fun r => (a r).L i))
  refine formula.and ?_ (formula.not ?_)
  · simp only [tied_sq_iff]
    exact formula.all fun i => (D.fixed (fun r => i ∈ (a r).T)).imp
      (formula.all fun j => (D.fixed (fun r => j ∈ (a r).T)).imp
      ((g i).square.eq (g j).square))
  · unfold Compatible
    apply exists_space
    let B := D.next.next.next
    have b (i : α) := (g i).lift.lift.lift.dot (D.last_space.sub
      (B.vector_const (fun r => (a r).v i)))
    exact formula.all fun i => (B.fixed (fun r => i ∈ (a r).T)).imp
      (formula.all fun j => (B.fixed (fun r => j ∈ (a r).T)).imp
      ((b i).eq (b j)))

theorem cuts (α : Type) [Fintype α] :
    ∃ m : ℕ, ∀ (L : α → Site R3) (T : Finset α) (v : α → R3),
      ∃ C : Finset ℝ, C.card ≤ m ∧ ∀ t ∉ C, ∀ x ∈ ties (travel L v t) T,
        Compatible (travel L v t) T x v := by
  have g := finite_parameters (P:=@bad α)
    (test id (scalar_line (Motion α)).lift.lift.lift (line _).last_space)
    (fun _ _ _ _ d h => h.self_of_nhds.2 (follow d (h.mono fun _ k => k.1)))
  obtain ⟨m,e⟩ := g
  refine ⟨m,?_⟩
  intro L T v
  obtain ⟨C,c,h⟩ := e ⟨L,T,v⟩
  refine ⟨C,c,?_⟩
  intro t ht x tie
  exact by_contra fun k => ht (h t ⟨x,tie,k⟩)

end Motion

end Voronoi.Exponent
