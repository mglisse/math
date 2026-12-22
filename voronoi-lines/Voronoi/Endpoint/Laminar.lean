import Voronoi.Endpoint.Roots

/-!
# Counting all nonempty sets in a nested family
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

/-- The nonempty sets in any laminar family are linearly many.
Split at a maximal proper member, leaving just the whole ground set
that may fail to lie entirely on one side. -/
theorem nested_count {U : Finset ι} {V : Finset (Finset ι)}
    (nonempty : U.Nonempty) (sub : ∀ s ∈ V, s.Nonempty ∧ s ⊆ U)
    (nest : ∀ s ∈ V, ∀ t ∈ V, (s ∩ t).Nonempty → s ⊆ t ∨ t ⊆ s) :
    V.card + 1 ≤ 2*U.card := by
  induction U using Finset.strongInductionOn generalizing V with
  | _ U ih =>
    by_cases h : (V.erase U).Nonempty
    · obtain ⟨S,m⟩ := exists_maximal h
      obtain ⟨d,a⟩ := mem_erase.mp m.1
      obtain ⟨b,c⟩ := sub S a
      have l : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨c,d⟩
      have n : (U \ S).Nonempty := sdiff_nonempty.mpr l.2
      have r : U \ S ⊂ U := by
        obtain ⟨x,mx⟩ := b
        exact (ssubset_iff_of_subset sdiff_subset).mpr
          ⟨x,c mx,fun g => (mem_sdiff.mp g).2 mx⟩
      let F := fun T => V.filter (· ⊆ T)
      have bound (T : Finset ι) (nt : T.Nonempty) (s : T ⊂ U) :
          (F T).card + 1 ≤ 2*T.card := by
        exact ih T s nt (fun _ z =>
          ⟨(sub _ (mem_filter.mp z).1).1,(mem_filter.mp z).2⟩)
          (fun _ z _ w => nest _ (mem_filter.mp z).1 _ (mem_filter.mp w).1)
      have inc : V ⊆ insert U (F S ∪ F (U \ S)) := by
        intro T mt
        by_cases e : T = U
        · exact mem_insert.mpr (.inl e)
        apply mem_insert_of_mem
        by_cases p : (T ∩ S).Nonempty
        · have g := (nest _ mt _ a p).elim id (m.2 (mem_erase.mpr ⟨e,mt⟩))
          exact mem_union_left _ (mem_filter.mpr ⟨mt,g⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mt,fun x mx => mem_sdiff.mpr
            ⟨(sub _ mt).2 mx,fun t => p ⟨x,mem_inter.mpr ⟨mx,t⟩⟩⟩⟩)
      have e := (card_le_card inc).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
      have z := card_sdiff_add_card_eq_card c
      have t := bound _ b l
      have u := bound _ n r
      omega
    · have l : V ⊆ {U} := fun x hx => mem_singleton.mpr (by
        by_contra v
        exact h ⟨x,mem_erase.mpr ⟨v,hx⟩⟩)
      have := (card_le_card l).trans_eq (card_singleton _)
      have := card_pos.mpr nonempty
      omega

end
end Voronoi.Endpoint
