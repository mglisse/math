import Voronoi.Levels.Constant

/-!
# An absolute bound on the number of minima on a pair or triple locus
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

open RealAlgebra RealAlgebra.Context Frame

section Formulas
variable {A R W : Type*} [CommRing R] {D : Context A W R} {X Y : A → W → R3}

theorem order_formula (p : D.vector X) (q : D.vector Y) (f : A → R3) :
    D.formula (fun a z => Prefer (f a) (X a z) (Y a z)) := by
  have l := p.sub (D.vector_const f)
  have r := q.sub (D.vector_const f)
  have k (v : R3) := p (fun _ => v)
  have m (v : R3) := q (fun _ => v)
  refine ((l.dot l).le (r.dot r)).and (((l.dot l).eq (r.dot r)).imp ?_)
  refine ((k _).le (m _)).and (((k _).eq (m _)).imp ?_)
  refine ((k _).le (m _)).and (((k _).eq (m _)).imp ?_)
  exact ((k _).le (m _)).and (((k _).eq (m _)).imp (D.fixed (fun _ => True)))

theorem low_iff {B : Set R3} : Low o B x ↔ x ∈ B ∧
    ∃ r : ℝ, 0 < r ∧ ¬ ∃ y : R3, ‖y-x‖ ≤ r ∧ y ∈ B ∧ ¬ Prefer o x y := by
  simp only [Low,Metric.nhds_basis_closedBall.eventually_iff,Metric.mem_closedBall,
    dist_eq_norm,not_exists,not_and,not_not]

theorem low_formula (p : D.vector X) (u : A → Single 3) (f : A → R3) :
    D.formula (fun a z => Low (f a) (ties (u a).L (u a).V) (X a z)) := by
  simp only [low_iff]
  apply formula.and (equal_formula p u)
  apply formula.exists_real
  apply formula.and D.last.pos
  apply formula.not
  apply exists_space
  have q := p.lift.lift.lift.lift
  have r := D.next.last_space
  exact ((r.sub q).norm_le D.last.lift.lift.lift).and ((equal_formula r u).and
    (order_formula q r f).not)

end Formulas

def FewMin (d : ℕ) :=
  ∀ {α : Type} [Nonempty α] (L : α → Site R3) (U : Finset α), U.card ≤ 3 →
    ∀ o (A : Finset R3), (∀ x ∈ A, Low o (ties L U) x) → A.card ≤ d

theorem few_min : ∃ d : ℕ, 1 ≤ d ∧ FewMin d := by
  let A := Single 3 × R3
  obtain ⟨d,p,g⟩ := space_bound (A:=A) (P:=fun a x => Low a.2 (ties a.1.L a.1.V) x)
    (low_formula (xyz_poly A) Prod.fst Prod.snd)
  refine ⟨d,p,?_⟩
  intro α ne L U n o S h
  obtain ⟨i⟩ := ne
  obtain ⟨f,w⟩ := g (⟨α,U,n,L,i,i⟩,o)
  have inj : Function.Injective (fun a : S => f a) := by
    intro x y e
    exact Subtype.ext (low_joined (w x y (h x x.property) e))
  simpa using Fintype.card_le_of_injective _ inj

end Voronoi.Levels
