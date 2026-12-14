import Voronoi.Arbitrary.ContinuingCount

/-!
# Features meeting an unrestricted equality set with no larger ties
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

namespace Cell

variable [Fintype α] {W : Set R3} {C : Cell L} {A : Finset (Cell L)}

/-- There is a representative in W, and the closure of the feature
cannot reach a larger tie while remaining in W. -/
structure Uncut (C : Cell L) (W : Set R3) : Prop where
  equal : W ⊆ ties L C.labels
  meets : ∃ z ∈ W, z ∈ C.part
  full : ∀ z ∈ W, z ∈ closure C.part → Exact L C.labels z

theorem Uncut.path (h : C.Uncut W) (m : x ∈ C.part)
    (j : JoinedIn W x y) : y ∈ C.part := by
  have b : y ∈ W := j.target_mem
  have e := C.propagate_path j (subset_closure m) (by
    intro z hz g
    have q := h.full z hz g
    filter_upwards [outside_near q,C.relative_open (C.closed g q)] with w o l v
    by_cases ne : C.labels.Nonempty
    · exact subset_closure (l (Exact.of_ties ne (h.equal v) o))
    · haveI : IsEmpty α := by
        apply not_nonempty_iff.mp
        intro a
        exact ne q.nonempty
      exact subset_closure (l (fun i => isEmptyElim i)))
  exact C.closed e (h.full _ b e)

theorem uncut_bound (tag : Taggable d W) (h : ∀ C ∈ A, C.Uncut W) : A.card ≤ d := by
  obtain ⟨f,u⟩ := tag
  choose z hz using fun C : A => (h C C.property).meets
  have inj : Function.Injective (fun C : A => f (z C)) := by
    intro C D e
    exact Subtype.ext (common ((h C C.property).path (hz C).2
      (u _ _ (hz C).1 (hz D).1 e)) (hz D).2)
  simpa using Fintype.card_le_of_injective _ inj

theorem uncut_tie (ne : C.labels.Nonempty) (m : ∀ T x, Top C T x → T = C.labels) :
    C.Uncut (ties L C.labels) := by
  refine ⟨Set.Subset.rfl,⟨_,C.win.tied,C.inside⟩,?_⟩
  intro z hz b
  have a := C.top
  rw [m _ _ C.top] at a
  exact (a.also ne hz b).wins

theorem exposed_pair [Nonempty α] (size : 2 ≤ C.labels.card) (sm : C.support.card ≤ 2) :
    C.labels.card = 2 ∧ C.Uncut (ties L C.labels) := by
  have c := Finset.card_le_card C.top.subset
  refine ⟨by omega,uncut_tie C.win.nonempty ?_⟩
  intro T x h
  exact (Finset.eq_of_subset_of_card_le h.subset ((C.top.largest _ _ h.reached h.wins).trans
    (sm.trans size))).symm

theorem uncut_pairs [Nonempty α] (c : Tags d)
    (h : ∀ C ∈ A, C.labels.card = 2 ∧ C.Uncut (ties L C.labels)) :
    A.card ≤ d * (Fintype.card α)^2 := by
  let Y := Finset.powersetCard 2 (Finset.univ : Finset α)
  have f (C) (m : C ∈ A) : C.labels ∈ Y := mem_powersetCard.mpr ⟨subset_univ _,(h C m).1⟩
  have e (T) (ht : T ∈ Y) : (A.filter fun C => C.labels = T).card ≤ d := by
    apply uncut_bound (c.plain L T ((mem_powersetCard.mp ht).2.le.trans (by decide)))
    intro C m
    obtain ⟨a,b⟩ := mem_filter.mp m
    rw [← b]
    exact (h C a).2
  have b : Y.card ≤ (Fintype.card α)^2 := by
    unfold Y
    rw [Finset.card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  exact (Finset.card_le_mul_card_image_of_maps_to f d e).trans (Nat.mul_le_mul_left _ b)

end Cell

end Voronoi.Arbitrary
