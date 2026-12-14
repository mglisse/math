import Voronoi.Exponent.SpaceTests

/-!
# Bounded lists of competitors
-/

namespace Voronoi.RealAlgebra.Context

open Exponent Set Finset
open scoped Classical

variable {A W R : Type*} [CommRing R] {D : Context A W R}
variable {X Y : A → W → R3} {f g : A → W → ℝ} {F G : A → W → Prop}
variable {n m q l : ℕ}

variable {ι β : A → Type}

theorem strict (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ n)
    (i j : ∀ a, ι a) (H : ∀ a, ι a → W → ℝ)
    (p : ∀ k : (∀ a, ι a), D.scalar (fun a w => H a (k a) w)) :
    D.formula (fun a w => ∀ k ∈ V a, k ≠ i a → k ≠ j a → H a k w < H a (i a) w) := by
  refine formula.bounded V small i ?_
  intro k
  exact (D.fixed (fun a => k a ≠ i a)).imp ((D.fixed (fun a => k a ≠ j a)).imp
    ((p k).lt (p i)))

theorem unique [∀ a, Fintype (ι a)] (small : ∀ a, Fintype.card (ι a) ≤ n)
    (i : ∀ a, ι a) (H : ∀ a, ι a → W → ℝ)
    (p : ∀ k : (∀ a, ι a), D.scalar (fun a w => H a (k a) w)) :
    D.formula (fun a w => ∀ k, i a ≠ k → H a k w < H a (i a) w) := by
  have g : D.formula (fun a w => ∀ k ∈ (univ : Finset (ι a)),
      i a ≠ k → H a k w < H a (i a) w) := by
    refine formula.bounded _ (n:=n) (fun a => by rw [card_univ]; exact small a) i ?_
    intro k
    exact (D.fixed (fun a => i a ≠ k a)).imp ((p k).lt (p i))
  simpa only [Finset.mem_univ,forall_const] using g

theorem scalar.side (p : D.scalar f) (b : A → Bool) :
    D.formula (fun a w => LiftedSlice.side (b a) (f a w)) := by
  have z := D.scalar_real 0
  refine (((D.fixed (fun a => b a = true)).imp (z.le p)).and
    ((D.fixed (fun a => b a = false)).imp (p.le z))).congr ?_
  intro a w
  cases b a <;> simp [LiftedSlice.side]

namespace vector

variable (p : D.vector X) (s : A → Scale R3)
include p

theorem signed (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ n)
    (i j : ∀ a, ι a) (L : ∀ a, ι a → Site R3) (b : ∀ a, ι a → Bool) :
    D.formula (fun a w => LiftedSlice.Win (L a) (V a) (b a) (i a) (j a) (X a w)) := by
  have h := strict V small i j (fun a k w => (L a k).score (X a w))
    (fun k => p.score (fun a => L a (k a)))
  refine ((D.fixed (fun a => i a ∈ V a ∧ j a ∈ V a ∧ i a ≠ j a)).and
    (((p.score (fun a => L a (i a))).eq (p.score (fun a => L a (j a)))).and
    (h.and (((p.station (fun a => L a (i a))).side (fun a => b a (i a))).and
      ((p.station (fun a => L a (j a))).side (fun a => b a (j a))))))).congr ?_
  intro a w
  exact ⟨fun ⟨⟨l,r,d⟩,e,g,f,z⟩ => ⟨l,r,d,e,g,f,z⟩,
    fun v => ⟨⟨v.left,v.right,v.diff⟩,v.tie,v.strict,v.first,v.second⟩⟩

theorem pair (V : ∀ a, Finset (ι a)) (small : ∀ a, (V a).card ≤ n)
    (i j : ∀ a, ι a) (L : ∀ a, ι a → Site R3) :
    D.formula (fun a w => Local.PairWin (s a) (L a) (V a) (i a) (j a) (X a w)) := by
  have h := strict V small i j (fun a k w => (s a).f (L a k) (X a w))
    (fun k => p.scaled_score s (fun a => L a (k a)))
  refine (((p.scaled_score s (fun a => L a (j a))).eq
    (p.scaled_score s (fun a => L a (i a)))).and h).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.equal,h.strict⟩⟩

variable [∀ a, Fintype (ι a)] [∀ a, Fintype (β a)]
variable (left : ∀ a, Fintype.card (ι a) ≤ n) (right : ∀ a, Fintype.card (β a) ≤ m)
variable (i : ∀ a, ι a) (j : ∀ a, β a)
variable (L : ∀ a, ι a → Site R3) (B : ∀ a, β a → Site R3)
include left right

theorem win : D.formula (fun a w => Mixed.Win (L a) (B a) (i a) (j a) (X a w)) := by
  have l := unique left i (fun a k w => (L a k).score (X a w))
    (fun k => p.score (fun a => L a (k a)))
  have r := unique right j (fun a k w => (B a k).score (X a w))
    (fun k => p.score (fun a => B a (k a)))
  refine (((p.score (fun a => L a (i a))).eq
    (p.score (fun a => B a (j a)))).and (l.and r)).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.tie,h.left,h.right⟩⟩

theorem both : D.formula (fun a w => Local.Both (s a) (L a) (B a) (i a) (j a) (X a w)) := by
  have l := unique left i (fun a k w => (s a).f (L a k) (X a w))
    (fun k => p.scaled_score s (fun a => L a (k a)))
  have r := unique right j (fun a k w => (s a).f (B a k) (X a w))
    (fun k => p.scaled_score s (fun a => B a (k a)))
  refine (((p.scaled_score s (fun a => L a (i a))).eq
    (p.scaled_score s (fun a => B a (j a)))).and (l.and r)).congr ?_
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.tie,h.left,h.right⟩⟩

end vector

end Voronoi.RealAlgebra.Context
