import Voronoi.Exponent.Runs

/-!
# Simultaneous one-parameter tests

A bounded set of cuts suffices. Apply the result to closed spans
of disjoint pairs of consecutive blocks. The tests need only pass
somewhere on each span, at possibly different parameter values.
-/

namespace Voronoi.Exponent

open Set

variable {ι J : Type*} {V : Finset ι} {S : Finset J} {P : ι → ℝ → Prop}
variable {L R : J → ℝ} {D : ℕ}

def FewCuts (V : Finset ι) (P : ι → ℝ → Prop) (D : ℕ) : Prop :=
  ∃ C : Finset ℝ, C.card ≤ D ∧
    ∀ x y, (∀ t ∈ Icc x y, t ∉ C) → ∀ e ∈ V, ∀ b ∈ Icc x y, P e b →
      ∀ a ∈ Icc x y, P e a

structure Spans (S : Finset J) (L R : J → ℝ) (D : ℕ) : Prop where
  many : D < S.card
  disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Icc (L i) (R i)) (Icc (L j) (R j))

theorem Spans.of_ordered [LinearOrder J] (many : D < S.card)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → R i < L j) : Spans S L R D := by
  refine ⟨many,fun i hi j hj ne => Set.disjoint_left.mpr fun x a b => ?_⟩
  rcases ne.lt_or_gt with h|h
  · exact (sep i hi j hj h).not_ge (b.1.trans a.2)
  · exact (sep j hj i hi h).not_ge (a.1.trans b.2)

theorem Spans.common (spans : Spans S L R D) (cuts : FewCuts V P D)
    (hits : ∀ i ∈ S, ∀ e ∈ V, ∃ t ∈ Icc (L i) (R i), P e t) :
    ∃ i ∈ S, ∀ t ∈ Icc (L i) (R i), ∀ e ∈ V, P e t := by
  obtain ⟨C,count,cut⟩ := cuts
  have large : C.card + (∅ : Finset ℕ).card < S.card := by
    simpa using count.trans_lt spans.many
  obtain ⟨i,hi,free,_⟩ :=
    Local.select_run (P:=fun _ _ => True) large spans.disj (by simp)
  refine ⟨i,hi,fun t ht e he => ?_⟩
  obtain ⟨b,hb,hit⟩ := hits i hi e he
  exact cut _ _ free e he b hb hit t ht

theorem Spans.interval (spans : Spans S L R D)
    {A B : J → ℝ} (sub : ∀ i ∈ S, Icc (A i) (B i) ⊆ Icc (L i) (R i))
    (cuts : FewCuts V P D)
    (hits : ∀ i ∈ S, ∀ e ∈ V, ∃ t ∈ Icc (L i) (R i), P e t) :
    ∃ i ∈ S, ∀ t ∈ Icc (A i) (B i), ∀ e ∈ V, P e t := by
  obtain ⟨i,hi,all⟩ := spans.common cuts hits
  exact ⟨i,hi,fun t ht => all t (sub _ hi ht)⟩

end Voronoi.Exponent
