import Voronoi.Arbitrary.Noncontinuing

/-!
# Counting maximal ties paid by one triple component
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Cell

variable [Fintype α] {C : Cell L}

noncomputable def support (C : Cell L) : Finset α := (has_top C).choose
noncomputable def center (C : Cell L) := (has_top C).choose_spec.choose

theorem top (C : Cell L) : Top C C.support C.center := (has_top C).choose_spec.choose_spec

noncomputable def available (C : Cell L) := singles L C.support C.center

theorem available_sub (C : Cell L) : C.available ⊆ C.support := singles_sub

theorem available_triple (C : Cell L) (sub : U ⊆ C.available) (n : U.card = 3) :
    Triple L U C.center := singles_triple C.top.wins.tied sub n

theorem Kept.source (h : Kept C) :
    3 ≤ C.available.card ∧ C.support.card ≤ 2*C.available.card :=
  h.rich _ _ C.top

variable {β : Type} {E : β → Cell L} {B : Finset β}

/-- Objects attached to features can be counted at a common maximum.
We use this with the features themselves, then with their label entries. -/
def AtTop (E : β → Cell L) (B : Finset β) (d : ℕ) :=
  ∀ (T : Finset α) (x : R3) (Y : Finset β), Y ⊆ B →
    (∀ i ∈ Y, Top (E i) T x) → Y.card ≤ d^9*T.card

omit [Fintype α] in
theorem AtTop.mono {Y : Finset β} (pay : AtTop E B d) (sub : Y ⊆ B) : AtTop E Y d :=
  fun T x Z u => pay T x Z (u.trans sub)

/-- Fix a component of the three-way equality curve with distinct feet.
The continuation lemma brings every feature in this group to one maximum. -/
theorem price_triple [Nonempty α] (c : Tags d) (pay : AtTop E B d) (n : U.card = 3)
    (h : ∀ i ∈ B, Kept (E i) ∧ (E i).support.card < 2*b ∧ U ⊆ (E i).available) :
    B.card ≤ d^10 * (2*b) := by
  obtain ⟨tag,f⟩ := c.triple L U n.le
  let code := fun i => tag (E i).center
  have l (i) (m : i ∈ B) := (E i).available_triple (h i m).2.2 n
  have g (a : Fin d) : (B.filter fun i => code i = a).card ≤ d^9 * (2*b) := by
    by_cases ne : (B.filter fun i => code i = a).Nonempty
    · obtain ⟨j,m⟩ := ne
      obtain ⟨hj,e⟩ := mem_filter.mp m
      refine (pay (E j).support (E j).center _ (filter_subset _ _) ?_).trans
        (Nat.mul_le_mul_left _ (h j hj).2.1.le)
      intro i mi
      obtain ⟨mc,v⟩ := mem_filter.mp mi
      obtain ⟨k,_,sub⟩ := h i mc
      have u := f _ _ (l i mc) (l j hj) (v.trans e.symm)
      have z := k.follow (E i).top (sub.trans (E i).available_sub) u
      exact (z.wins.unique (E j).top.wins) ▸ z
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  exact (pay_finite code g).trans_eq (by rw [Fintype.card_fin]; ring)

end Cell

end Voronoi.Arbitrary
