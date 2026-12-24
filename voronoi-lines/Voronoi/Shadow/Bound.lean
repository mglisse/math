import Voronoi.Shadow.Peel

/-!
# Counting four element sets by peeling pairs in the lower shadow
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}

theorem reconstruct (four : ∀ S ∈ M, S.card = 4) (m₀ : S ∈ occurrences M e) :
    ∃ T ∈ occurrences (triples M) e, ∃ U ∈ occurrences (triples M) e, T ∪ U = S := by
  obtain ⟨m,e₀⟩ := mem_occurrences.mp m₀
  obtain ⟨p,q,z⟩ := mem_two.mp e₀
  have g : ({e.1,e.2} : Finset α) ⊆ S := insert_subset p (singleton_subset_iff.mpr q)
  have h : (S \ {e.1,e.2}).card = 2 := by rw [card_sdiff_of_subset g,four S m]; simp [z.ne]
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp h
  have v := sdiff_union_of_subset g
  rw [eq] at v
  have keep (a) (ha : a ∈ S \ {e.1,e.2}) :
      insert a {e.1,e.2} ∈ occurrences (triples M) e := by
    obtain ⟨u,w⟩ := mem_sdiff.mp ha
    refine mem_occurrences.mpr ⟨mem_triples.mpr ⟨S,m,insert_subset u g,?_⟩,mem_two.mpr ?_⟩
    · rw [card_insert_of_notMem w]; simp [z.ne]
    exact ⟨by simp,by simp,z⟩
  refine ⟨_,keep x (by rw [eq];simp),_,keep y (by rw [eq];simp),?_⟩
  rw [← v]
  ext a
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

theorem at_pair (four : ∀ S ∈ M, S.card = 4) (e : α × α) :
    (occurrences M e).card ≤ (occurrences (triples M) e).card^2 := by
  let T := occurrences (triples M) e
  have incl : occurrences M e ⊆ (T ×ˢ T).image fun t => t.1 ∪ t.2 := by
    intro S h
    obtain ⟨U,u,V,v,w⟩ := reconstruct four h
    exact mem_image.mpr ⟨(U,V),mem_product.mpr ⟨u,v⟩,w⟩
  exact ((card_le_card incl).trans card_image_le).trans_eq (by rw [card_product,pow_two])

/-- The factor d need only hold after taking the shadow of each
subfamily of quartets. The subfamilies may share witnesses. -/
theorem quartets (four : ∀ S ∈ M, S.card = 4)
    (shadow : ∀ U ⊆ M, (triples U).card ≤ d*(support U).card) :
    M.card ≤ (9*d)^2 * (support M).card := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨e,he,b⟩ := choose_pair four h (shadow _ Subset.rfl)
    let B := M.filter fun S => e ∉ two S
    have sub : B ⊆ M := filter_subset ..
    have out : e ∉ support B := by
      intro hx
      obtain ⟨S,u,f⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp u).2 f
    have gap := card_lt_card (show support B ⊂ support M from
      ⟨support_mono sub,fun a => out (a he)⟩)
    have lt : B ⊂ M := ⟨sub,fun a => out (support_mono a he)⟩
    have c := ih B lt (fun _ m => four _ (sub m)) (fun U u => shadow U (u.trans sub))
    have z := (at_pair four e).trans (Nat.pow_le_pow_left b 2)
    have paid : (occurrences M e).card+B.card = M.card := card_filter_add_card_filter_not ..
    have cap := Nat.mul_le_mul_left ((9*d)^2) gap
    rw [Nat.mul_succ] at cap
    omega

end
end Voronoi.Shadow
