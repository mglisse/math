import Voronoi.Spots.Table

/-!
# Counting the choices of a point with each pair
-/

namespace Voronoi.Spots

open Finset Timeline Tickets Lanes
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] {I : Finset ι}
variable {a : Trio ι α} {l r : ι → ℕ} {e : ι → α × α} {h b D n K : ℕ}


omit [Fintype α] in
/-- If all three labels can be found from a table, the triple itself may
serve as a point record for each of its three pairs. -/
theorem units_bound {R : Runs.Book α ℕ} (v : a.Valid I)
    (low : ∀ i ∈ I, l i ≤ r i)
    (all : ∀ i ∈ I, All R a i (l i) (r i)) (deg : R.degree D)
    (c : Option Bool) :
    ∃ t : ι → ℕ, units I (a.pair c) t ≤ R.rows.card * (2+3*D) ∧
      ∀ i ∈ I, l i ≤ t i ∧ t i ≤ r i := by
  let e := a.pair c
  let H := I.filter fun i => a.labels i ∈ R.decode
  have sm : H.card ≤ R.rows.card * (3*D) := by
    have d : H.image a.labels ⊆ R.decode :=
      image_subset_iff.mpr (fun _ m => (mem_filter.mp m).2)
    rw [← card_image_of_injOn (v.1.mono (show H ⊆ I from filter_subset _ _))]
    exact (card_le_card d).trans (Runs.decode_size deg)
  have f (i) (m : i ∈ I) : ∃ t, (l i ≤ t ∧ t ≤ r i) ∧
      (i ∈ H ∨ (t,e i) ∈ R.rows ∨ (t,(e i).swap) ∈ R.rows) := by
    by_cases h : a.labels i ∈ R.decode
    · exact ⟨l i,⟨le_rfl,low i m⟩,.inl (mem_filter.mpr ⟨m,h⟩)⟩
    have p := hidden v m (linear _) (low i m) (all i m) h
    obtain ⟨u,x,g,j,k⟩ := p.row (all i m) c
    refine ⟨u.1,⟨j,k⟩,.inr ?_⟩
    rcases g with ⟨d,w⟩|⟨d,w⟩
    · exact .inl ((show u = (u.1,e i) from Prod.ext rfl (Prod.ext d w)) ▸ x)
    exact .inr ((show u = (u.1,(e i).swap) from Prod.ext rfl (Prod.ext d w)) ▸ x)
  choose! t p q using f
  refine ⟨t,?_,p⟩
  letI : DecidableEq ℕ := Classical.typeDecidableEq _
  let g (i) := (e i,t i)
  let a₁ := fun z : ℕ × α × α => (z.2,z.1)
  let a₂ := fun z : ℕ × α × α => (z.2.swap,z.1)
  have sub : I.image g ⊆ (R.rows.image a₁ ∪ R.rows.image a₂) ∪ H.image g := by
    apply image_subset_iff.mpr
    intro i m
    rcases q i m with s|s|s
    · exact mem_union_right _ (mem_image_of_mem _ s)
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem a₁ s))
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem a₂ s))
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  refine (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
    (card_image_le.trans sm)).trans_eq ?_
  ring

end
end Voronoi.Spots
