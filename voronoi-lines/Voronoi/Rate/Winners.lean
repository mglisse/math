import Voronoi.Rate.Space

/-!
# Polynomially many tests for strict edge witnesses
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Context Exponent

namespace Tower

variable {D : Tower W} {G : Type 1} {b : G → ℕ} {Y : G → W → R3}
variable {ι β : G → Type}

variable (p : (D.ctx G).vector Y)
include p

theorem strict_scores (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ b a)
    (i j : ∀ a, ι a) (L : ∀ a, ι a → Site R3) :
    D.uniform b (fun a w => ∀ k ∈ V a, k ≠ i a → k ≠ j a →
      (L a k).score (Y a w) < (L a (i a)).score (Y a w)) :=
  strict V small i j (fun a k w => (L a k).score (Y a w))
    ((D.vector_pull p Sigma.fst).score (fun g => L g.1 g.2)) (p.score (fun a => L a (i a)))

theorem signed (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ b a)
    (i j : ∀ a, ι a) (L : ∀ a, ι a → Site R3) (f : ∀ a, ι a → Bool) :
    D.uniform b (fun a w => LiftedSlice.Win (L a) (V a) (f a) (i a) (j a) (Y a w)) := by
  have h := D.strict_scores p V small i j L
  have core := ((D.ctx G).fixed (fun a => i a ∈ V a ∧ j a ∈ V a ∧ i a ≠ j a)).and
    ((p.score (fun a => L a (i a))).eq (p.score (fun a => L a (j a))))
  have sides := ((p.station (fun a => L a (i a))).side (fun a => f a (i a))).and
    ((p.station (fun a => L a (j a))).side (fun a => f a (j a)))
  refine ((D.basic b (core.and sides)).and h).congr ?_
  exact fun _ _ => ⟨fun ⟨⟨⟨⟨l,r,d⟩,e⟩,q,z⟩,g⟩ => ⟨l,r,d,e,g,q,z⟩,
    fun v => ⟨⟨⟨⟨v.left,v.right,v.diff⟩,v.tie⟩,v.first,v.second⟩,v.strict⟩⟩

theorem pair (s : G → Scale R3) (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ b a)
    (i j : ∀ a, ι a) (L : ∀ a, ι a → Site R3) :
    D.uniform b (fun a w => Local.PairWin (s a) (L a) (V a) (i a) (j a) (Y a w)) := by
  have h := strict (D:=D) V small i j (fun a k w => (s a).f (L a k) (Y a w))
    ((D.vector_pull p Sigma.fst).scaled_score (fun g => s g.1) (fun g => L g.1 g.2))
    (p.scaled_score s (fun a => L a (i a)))
  refine ((D.basic b ((p.scaled_score s (fun a => L a (j a))).eq
    (p.scaled_score s (fun a => L a (i a))))).and h).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.equal,h.strict⟩⟩

variable [∀ a, Fintype (ι a)] [∀ a, Fintype (β a)]
variable (left : ∀ a, Fintype.card (ι a) ≤ b a) (right : ∀ a, Fintype.card (β a) ≤ b a)
variable (i : ∀ a, ι a) (j : ∀ a, β a)
variable (L : ∀ a, ι a → Site R3) (M : ∀ a, β a → Site R3)
include left right

theorem win : D.uniform b (fun a w => Mixed.Win (L a) (M a) (i a) (j a) (Y a w)) := by
  have l := unique (D:=D) left i (fun a k w => (L a k).score (Y a w))
    ((D.vector_pull p Sigma.fst).score (fun g => L g.1 g.2)) (p.score (fun a => L a (i a)))
  have r := unique (D:=D) right j (fun a k w => (M a k).score (Y a w))
    ((D.vector_pull p Sigma.fst).score (fun g => M g.1 g.2)) (p.score (fun a => M a (j a)))
  refine ((D.basic b ((p.score (fun a => L a (i a))).eq
    (p.score (fun a => M a (j a))))).and (l.and r)).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.tie,h.left,h.right⟩⟩

theorem both (s : G → Scale R3) :
    D.uniform b (fun a w => Local.Both (s a) (L a) (M a) (i a) (j a) (Y a w)) := by
  have l := unique (D:=D) left i (fun a k w => (s a).f (L a k) (Y a w))
    ((D.vector_pull p Sigma.fst).scaled_score (fun g => s g.1) (fun g => L g.1 g.2))
    (p.scaled_score s (fun a => L a (i a)))
  have r := unique (D:=D) right j (fun a k w => (s a).f (M a k) (Y a w))
    ((D.vector_pull p Sigma.fst).scaled_score (fun g => s g.1) (fun g => M g.1 g.2))
    (p.scaled_score s (fun a => M a (j a)))
  refine ((D.basic b ((p.scaled_score s (fun a => L a (i a))).eq
    (p.scaled_score s (fun a => M a (j a))))).and (l.and r)).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.tie,h.left,h.right⟩⟩

end Tower

end Voronoi.Rate
