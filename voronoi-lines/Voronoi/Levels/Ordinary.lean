import Voronoi.Levels.Low
import Voronoi.Incidence.Contact

/-!
# Minima of features at ordinary points
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

noncomputable def base (o : R3) (C : Cell L) :=
  (minimum_exists o isClosed_closure C.nonempty.closure).choose

theorem bottom (o : R3) (C : Cell L) : Minimum o (closure C.part) (base o C) :=
  (minimum_exists o isClosed_closure C.nonempty.closure).choose_spec

variable [Fintype α] [Nonempty α]

noncomputable def active (o : R3) (C : Cell L) := winners L (base o C)

omit [Nonempty α] in
theorem base_subset (o : R3) (C : Cell L) : C.labels ⊆ active o C :=
  (C.weak_at (bottom o C).1).subset (exact_winners _ _)

theorem interior_low (m : Minimum o (closure C.part) x) (q : Exact L C.labels x) :
    Low o (ties L C.labels) x := by
  apply m.low q.tied
  filter_upwards [outside_near q,C.relative_open (C.closed m.1 q)] with y h k t
  exact subset_closure (k (Exact.of_ties q.nonempty t h))

theorem pair_count (f : FewMin d) (o : R3)
    (h : ∀ C ∈ A, 2 ≤ C.labels.card ∧ (active o C).card ≤ 2) :
    A.card ≤ d * (Fintype.card α)^2 := by
  have eq (C) (m : C ∈ A) := Finset.eq_of_subset_of_card_le (base_subset o C)
    ((h C m).2.trans (h C m).1)
  have ex (C) (m : C ∈ A) : Exact L C.labels (base o C) := by
    rw [eq C m]
    exact exact_winners _ _
  let Y := Finset.powersetCard 2 (Finset.univ : Finset α)
  have p (C) (m : C ∈ A) : C.labels ∈ Y :=
    mem_powersetCard.mpr ⟨subset_univ _,le_antisymm
      ((Finset.card_le_card (base_subset o C)).trans (h C m).2) (h C m).1⟩
  have g (T) (ht : T ∈ Y) : (A.filter fun C => C.labels = T).card ≤ d := by
    let B := A.filter fun C => C.labels = T
    have u : Set.InjOn (base o) (B : Set (Cell L)) := by
      intro C a D b e
      exact Cell.common (C.closed (bottom o C).1 (ex C (mem_filter.mp a).1))
        (e.symm ▸ D.closed (bottom o D).1 (ex D (mem_filter.mp b).1))
    rw [← card_image_of_injOn u]
    apply f L T ((mem_powersetCard.mp ht).2.le.trans (by decide)) o
    intro x m
    obtain ⟨C,c,rfl⟩ := mem_image.mp m
    rw [← (mem_filter.mp c).2]
    exact interior_low (bottom o C) (ex _ (mem_filter.mp c).1)
  have b : Y.card ≤ (Fintype.card α)^2 := by
    unfold Y
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  exact (Finset.card_le_mul_card_image_of_maps_to p d g).trans (Nat.mul_le_mul_left _ b)

structure Ordinary (o : R3) (C : Cell L) : Prop where
  many : 3 ≤ (active o C).card
  diff : Separate L (active o C) (base o C)
  low : ∀ U ⊆ active o C, U.card = 3 → Low o (ties L U) (base o C)

theorem ordinary (large : 3 ≤ (active o C).card)
    (diff : ¬ Common L C.labels (base o C)) (plain : ¬ Listed L (base o C)) :
    Ordinary o C := by
  have w : Exact L (active o C) (base o C) := exact_winners _ _
  have g : ¬ Common L (active o C) (base o C) :=
    fun a => diff (a.mono (base_subset o C))
  obtain ⟨s,c⟩ := (unlisted plain large).resolve_left g
  refine ⟨large,s,?_⟩
  intro U sub n
  have q : Triple L U (base o C) := ⟨n,sub_ties w.tied sub,s.mono sub⟩
  have l := bottom o C
  apply l.low q.equal
  by_cases e : C.labels = active o C
  · have a : Exact L C.labels (base o C) := e.symm ▸ w
    filter_upwards [c.win w sub q,C.relative_open (C.closed l.1 a)] with z b f t
    exact subset_closure (f (e.symm ▸ (b t : Exact L (active o C) z)))
  · have a := Cell.open_touch l.1 w e g (fun h => plain h.listed)
    filter_upwards [c.win w sub q,a] with z u v t
    exact v (u t)

end Voronoi.Levels
