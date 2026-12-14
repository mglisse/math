import Voronoi.Exponent.Composition
import Voronoi.Exponent.UniformTrees

/-!
# Continuing on a group, an occupied band or a single mark

It suffices to solve the full problem on each fiber. This handles
the case that only some pairs actually reach the fiber and that a
new geometric argument uses other supporters at the marks.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α β ν κ : Type} [LinearOrder α] {V : Finset α}
variable {M U : Finset (Finset α)} {p : Tree α ν}
variable {q h k L B R b c L' a : ℕ}

noncomputable def fiber (M : Finset (Finset α)) (f : Finset α → β) (S : Finset α) :=
  M.filter fun T => f T = f S

omit [LinearOrder α] in
theorem mem_fiber {f : Finset α → β} {S T : Finset α} :
    T ∈ fiber M f S ↔ T ∈ M ∧ f T = f S := mem_filter

omit [LinearOrder α] in
theorem self_fiber (f : Finset α → β) {S : Finset α} (hs : S ∈ M) :
    S ∈ fiber M f S := mem_fiber.mpr ⟨hs,rfl⟩

theorem occurrences_sub (sub : U ⊆ M) (e : α × α) : occurrences U e ⊆ occurrences M e :=
  fun _ h => mem_occurrences.mpr ⟨sub (mem_occurrences.mp h).1,(mem_occurrences.mp h).2⟩

namespace HasProgram

theorem marks [DecidableEq ν] (r : Program V (occurrences M) p κ q h L B R b)
    (f : Finset α → β) (same : ∀ S ∈ M, ∀ T ∈ M, p.node h S = p.node h T → f S = f T)
    (next : ∀ S ∈ M, HasProgram V (occurrences (fiber M f S)) q k L' B R c) :
    HasProgram V (occurrences M) q (h+k) (L+L') B R (b+c) := by
  refine append r ?_
  intro v
  by_cases hit : ∃ S ∈ M, p.node h S = v
  · obtain ⟨S,hs,eq⟩ := hit
    refine (next S hs).restrict ?_
    intro e T ht
    obtain ⟨mem,_,a⟩ := (r.route e).mem_reach.mp ht
    obtain ⟨t,z⟩ := mem_occurrences.mp mem
    exact mem_occurrences.mpr ⟨mem_fiber.mpr ⟨t,same T t S hs (a.trans eq.symm)⟩,z⟩
  · refine empty ?_
    intro e S hs
    obtain ⟨mem,_,a⟩ := (r.route e).mem_reach.mp hs
    exact hit ⟨S,(mem_occurrences.mp mem).1,a⟩

theorem partition (f : Finset α → β) (small : (M.image f).card ≤ R)
    (next : ∀ S ∈ M, HasProgram V (occurrences (fiber M f S)) q k L B R c) :
    HasProgram V (occurrences M) q (1+k) L B R c := by
  have bound (e : α × α) : ((occurrences M e).image f).card ≤ R :=
    (card_le_card (image_mono f (filter_subset _ _))).trans small
  have r := Program.split f V B q bound
  have same (S : Finset α) (_ : S ∈ M) (T : Finset α) (_ : T ∈ M)
      (eq : (Program.partition f).node 1 S = (Program.partition f).node 1 T) : f S = f T :=
    Option.some.inj eq
  simpa only [zero_add] using marks r f same next

theorem hierarchy {B₀ : ℕ} {P : Hierarchy (Finset α) β B₀ a}
    (adapted : Budget.Adapted P M f h)
    (r : Program V (occurrences M) P.traces κ q h L B R b)
    (next : ∀ S ∈ M, HasProgram V (occurrences (fiber M f S)) q k L' B R c) :
    HasProgram V (occurrences M) q (h+k) (L+L') B R (b+c) := by
  refine marks r f ?_ next
  intro S hs T ht eq
  change P.node h S = P.node h T at eq
  rw [← adapted.agrees _ hs,← adapted.agrees _ ht]
  refine card_le_one.mp (P.end_size adapted.height S).le _ (P.inside _ _).2 _ ?_
  rw [eq]
  exact (P.inside _ _).2

theorem single {S : Finset α} (small : S.card ≤ 4) (only : ∀ T ∈ M, T = S) :
    HasProgram V (occurrences M) q 1 1 B R 0 := by
  refine terminal small ?_
  intro e T ht
  obtain ⟨mem,z⟩ := mem_occurrences.mp ht
  rw [only T mem] at z
  exact ⟨(mem_two.mp z).1,(mem_two.mp z).2.1,(mem_two.mp z).2.2.ne⟩

theorem leaves {f : Finset α → β} (inj : Set.InjOn f (M : Set (Finset α)))
    (small : ∀ S ∈ M, S.card ≤ 4) (S : Finset α) (hs : S ∈ M) :
    HasProgram V (occurrences (fiber M f S)) q 1 1 B R 0 :=
  single (small _ hs) fun _ ht => inj (mem_fiber.mp ht).1 hs (mem_fiber.mp ht).2

end HasProgram

end Voronoi.Exponent.Count
