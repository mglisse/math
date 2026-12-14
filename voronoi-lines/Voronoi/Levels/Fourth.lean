import Voronoi.Levels.Ends

/-!
# One four-label test for each omitted line
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable [Fintype α] {P : Finset R3} {A : Finset (R3 × R3)} {E : Finset ((R3 × R3) × α)}
  {a : R3 × R3}

open Draw

def Success (L : α → Site R3) (P : Finset R3) (e : (R3 × R3) × α) (f : α → Color b) :=
  let V := kept Finset.univ f
  V ∩ extras L e.1 = {e.2} ∧
  ∃ U ⊆ winners L e.1.2, U ⊆ V ∧ Triple L U e.1.1 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L (shift f) t),
      Reached B V U (patch P e.1.1)

theorem End.test (h : End L P a) (e : Enough L a) (m : i ∈ extras L a) (b : ℕ) :
    Test (pool L a) 1 (Success (b:=b) L P (a,i)) := by
  refine test_four (singles_sub.trans subset_union_left) e.1 (h.pool_bound e) ?_
  intro U sub n
  have sm := sub.trans singles_sub
  have g : Triple L U a.1 := singles_triple (sub_ties (exact_winners L a.1).tied h.sub) sub n
  obtain ⟨ix,iy⟩ := mem_sdiff.mp (h.extra.1 m)
  have iu : i ∉ U := fun k => iy (sm k)
  obtain ⟨u,nu,push⟩ := h.drive U sm g i ix
  refine ⟨i,mem_union_right _ m,iu,u,nu,?_⟩
  intro f w
  let V := kept Finset.univ f
  have eq : V ∩ pool L a = insert i U := (intersect (subset_univ _)).trans w.1
  have iv : i ∈ V := (mem_inter.mp (eq.symm ▸ (mem_insert_self i U))).1
  have uv : U ⊆ V := fun j hj =>
    (mem_inter.mp (eq.symm ▸ (show j ∈ insert i U from mem_insert_of_mem hj))).1
  have few : V ∩ winners L a.2 = U := by
    refine Finset.Subset.antisymm ?_ (subset_inter uv sm)
    intro j hj
    obtain ⟨v,z⟩ := mem_inter.mp hj
    rcases mem_insert.mp (eq ▸ (show j ∈ V ∩ pool L a from
      mem_inter.mpr ⟨v,mem_union_left _ z⟩) : j ∈ insert i U) with rfl|b
    · exact (iy z).elim
    · exact b
  have one : V ∩ extras L a = {i} := by
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (mem_inter.mpr ⟨iv,m⟩))
    intro j hj
    obtain ⟨v,z⟩ := mem_inter.mp hj
    rcases mem_insert.mp (eq ▸ (show j ∈ V ∩ pool L a from
      mem_inter.mpr ⟨v,mem_union_right _ z⟩) : j ∈ insert i U) with rfl|b
    · exact mem_singleton_self _
    · exact ((mem_sdiff.mp (h.extra.1 z)).2 (sm b)).elim
  refine ⟨one,U,sm,uv,g,push V few iv _ ?_ ?_⟩
  · intro j hj
    have ne : j ≠ i := fun a => iu (a ▸ hj)
    rw [shift_color (w.2 _ (mem_insert_of_mem hj)),fourth_else ne,drive_zero]
  · rw [shift_color (w.2 _ (mem_insert_self _ _)),fourth_self]

end Voronoi.Levels
