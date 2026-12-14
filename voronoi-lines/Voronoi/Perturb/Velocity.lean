import Voronoi.Perturb.Translation
import Voronoi.RealAlgebra.SmoothLine

/-!
# Which motions of the lines admit a velocity of a tied center?
-/

namespace Voronoi.Exponent

open Set Filter Finset Nearest
open scoped Classical Topology

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L B : α → Site E} {S T U : Finset α} {i j a b : α} {x y z : E}
variable {v w : α → E} {s t : ℝ} {m n : ℕ}

/-- The order-one condition for following a tie during translation. -/
def Compatible (L : α → Site E) (T : Finset α) (x : E) (v : α → E) :=
  ∃ d : E, ∀ i ∈ T, ∀ j ∈ T,
    inner ℝ ((L i).residual x) (d - v i) = inner ℝ ((L j).residual x) (d - v j)

theorem tied_sq_iff : x ∈ ties L T ↔
    ∀ i ∈ T, ∀ j ∈ T, (L i).sqDist x = (L j).sqDist x := by
  simp only [ties,Set.mem_setOf,Site.sqDist,Site.distance]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
    forall_congr' fun _ => by constructor <;> intro e <;> linarith only [e]

theorem follow {X : ℝ → E} (d : HasDerivAt X y t)
    (h : ∀ᶠ s in 𝓝 t, X s ∈ ties (travel L v s) T) :
    Compatible (travel L v t) T (X t) v := by
  have move (i) : HasDerivAt (fun s => (travel L v s i).sqDist (X s))
      (2 * inner ℝ ((travel L v t i).residual (X t)) (y-v i)) t := by
    have e : HasDerivAt (fun s => X s - s • v i) (y-v i) t := by
      simpa only [one_smul] using d.fun_sub ((hasDerivAt_id' t).smul_const (v i))
    simp only [travel_sq]
    simp only [travel,translate,Site.translate_residual]
    exact (L i).sqDist_deriv e
  refine ⟨y,?_⟩
  intro i hi j hj
  have eq : (fun s => (travel L v s i).sqDist (X s)) =ᶠ[𝓝 t]
      fun s => (travel L v s j).sqDist (X s) :=
    h.mono fun _ e => tied_sq_iff.mp e i hi j hj
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (((move i).congr_of_eventuallyEq eq.symm).unique (move j))

open RealAlgebra RealAlgebra.Context

/-- A semialgebraic condition with a spatial witness, impossible
along any differentiable path of witnesses, holds for only boundedly
many parameters. -/
theorem finite_parameters {A : Type*} {P : A → ℝ → R3 → Prop}
    (h : (line A).next.next.next.formula
      (fun a z => P a z.1.1.1 (point z.1.1.2 z.1.2 z.2)))
    (bad : ∀ a t (X : ℝ → R3) d, HasDerivAt X d t →
      (∀ᶠ r in 𝓝 t, P a r (X r)) → False) :
    ∃ m : ℕ, ∀ a : A, ∃ C : Finset ℝ, C.card ≤ m ∧
      ∀ t, (∃ x, P a t x) → t ∈ C := by
  obtain ⟨m,step⟩ := three_lift (P:=fun a t x y z => P a t (point x y z)) h
  refine ⟨m,?_⟩
  intro a
  obtain ⟨C,c,g⟩ := step a
  refine ⟨C,c,?_⟩
  rintro t ⟨x,hx⟩
  by_contra ht
  obtain ⟨u,v,w,rfl⟩ := point_onto x
  obtain ⟨U,V,W,p,q,l,h⟩ := g t ht ⟨u,v,w,hx⟩
  obtain ⟨_,i⟩ := p.deriv_at
  obtain ⟨_,j⟩ := q.deriv_at
  obtain ⟨_,k⟩ := l.deriv_at
  let f := Frame.euclidean
  exact bad a t (fun s => point (U s) (V s) (W s)) _
    (((i.smul_const f.N).fun_add (j.smul_const f.T)).fun_add (k.smul_const f.e)) h

end Voronoi.Exponent
