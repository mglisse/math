import Voronoi.Exponent.LocalOrientation

/-!
# Choosing radial regimes for a bounded set of comparisons

Group two successive annuli into one candidate interval. Spans of
different candidates are well separated and hence at most one is
spoiled by each comparison. Semialgebraic witness cuts can be included
in the same argument.
-/

namespace Voronoi.Exponent.Local

open Set

variable {ι J : Type*} {S : Finset ι} {I : ι → Set ℝ} {ξ : ℝ}

/-- Price one candidate per test and one per ordinary cut. -/
theorem select_run {C : Finset ℝ} {A : Finset J} {P : J → ι → Prop}
    (many : C.card + A.card < S.card)
    (disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (unique : ∀ k ∈ A, ∀ i ∈ S, ∀ j ∈ S, ¬ P k i → ¬ P k j → i = j) :
    ∃ i ∈ S, (∀ x ∈ I i, x ∉ C) ∧ ∀ k ∈ A, P k i := by
  classical
  by_contra! h
  let T (i : ι) (z : ℝ ⊕ J) :=
    match z with
    | .inl x => x ∈ I i
    | .inr k => ¬ P k i
  have bad (i : ι) (hi : i ∈ S) : ∃ z ∈ C.disjSum A, T i z := by
    by_cases ok : ∀ x ∈ I i, x ∉ C
    · obtain ⟨k,hk,hp⟩ := h i hi ok
      exact ⟨.inr k,by simpa,hp⟩
    · push Not at ok
      obtain ⟨x,hx,hc⟩ := ok
      exact ⟨.inl x,by simpa,hx⟩
  choose! f mem fail using bad
  have inj : InjOn f (S : Set ι) := by
    intro i hi j hj eq
    have e := mem i hi
    have a := fail i hi
    have b := fail j hj
    rw [← eq] at b
    cases z : f i with
    | inl x =>
      rw [z] at a b
      by_contra ne
      exact Set.disjoint_left.mp (disj i hi j hj ne) a b
    | inr k =>
      rw [z] at e a b
      exact unique k (by simpa using e) i hi j hj a b
  have card := Finset.card_le_card_of_injOn f mem inj
  rw [Finset.card_disjSum] at card
  exact many.not_ge card

def Before (ξ : ℝ) (I J : Set ℝ) : Prop := ∀ t ∈ I, ∀ u ∈ J, t ≤ ξ^2*u

structure Candidates (S : Finset ι) (I : ι → Set ℝ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)
  gap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Before ξ (I i) (I j) ∨ Before ξ (I j) (I i)

variable {E : Type*} [NormedAddCommGroup E]

def Stable (G : Quad E) (ξ : ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, G.s*t ≤ ξ*G.p) ∨ (∀ t ∈ I, G.p ≤ ξ*G.s*t)

theorem Before.stable {I J : Set ℝ} (h : Before ξ I J) (pos : 0 < ξ) (G : Quad E) :
    Stable G ξ I ∨ Stable G ξ J := by
  by_cases a : ∀ t ∈ I, G.s*t ≤ ξ*G.p
  · exact Or.inl (Or.inl a)
  push Not at a
  obtain ⟨t,ht,large⟩ := a
  refine Or.inr (Or.inr fun u hu => ?_)
  apply le_of_mul_le_mul_left _ pos
  linarith only [large,mul_le_mul_of_nonneg_left (h t ht u hu) (Geometry.sn G)]

theorem Candidates.stable (h : Candidates S I ξ) {C : Finset ℝ} {A : Finset J}
    (many : C.card + A.card < S.card) (G : J → Quad E) :
    ∃ i ∈ S, (∀ x ∈ I i, x ∉ C) ∧ ∀ k ∈ A, Stable (G k) ξ (I i) := by
  apply select_run many h.disj
  intro k _ i hi j hj ni nj
  by_contra ne
  rcases h.gap i hi j hj ne with b|b
  · exact (b.stable h.pos (G k)).elim ni nj
  · exact (b.stable h.pos (G k)).elim nj ni

end Voronoi.Exponent.Local
