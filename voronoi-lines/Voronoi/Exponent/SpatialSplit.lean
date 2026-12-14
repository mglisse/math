import Voronoi.Exponent.Shell

/-!
# Balanced spatial subdivision

One remainder may be small. For the other children we retain the
separation estimate and the packing estimate simultaneously on all
subfamilies. The implicit order of removal is immaterial afterwards.
-/

namespace Voronoi.Exponent.Spatial

open Finset
open scoped Classical

variable {E : Type*} [MetricSpace E] {S T U V : Finset E} {F G : Finset (Finset E)}
variable {ℓ M D : ℕ}

noncomputable def gapFactor (M : ℕ) := 4*((M:ℝ)+1)

structure Split (S : Finset E) (F : Finset (Finset E)) (T : Finset E)
    (ℓ M : ℕ) : Prop where
  full : ∀ U ∈ F, U ⊆ S ∧ ℓ ≤ U.card ∧ 0 < width U
  rest : T ⊆ S ∧ T.card < ℓ
  cover : S ⊆ T ∪ F.biUnion id
  disjoint : ∀ U ∈ F, Disjoint U T
  sep : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → ∀ x ∈ U, ∀ y ∈ V,
    width U < gapFactor M*dist x y ∨ width V < gapFactor M*dist x y
  spaced : ∀ G ⊆ F, ∀ a, (∀ U ∈ G, a ≤ width U) → Spaced (G.biUnion id) ℓ a

theorem Child.add (p : Child S U ℓ M) (b : Split (S \ U) F T ℓ M) :
    Split S (insert U F) T ℓ M := by
  have sub (V : Finset E) (hv : V ∈ insert U F) : V ⊆ S := by
    rcases mem_insert.mp hv with rfl|f
    · exact p.sub
    · exact (b.full _ f).1.trans sdiff_subset
  have first (V : Finset E) (hv : V ∈ F) (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ V) :
      width U < gapFactor M*dist x y := by
    obtain ⟨ys,yu⟩ := mem_sdiff.mp ((b.full _ hv).1 hy)
    exact p.gap x hx y ys yu
  refine ⟨?_,⟨b.rest.1.trans sdiff_subset,b.rest.2⟩,?_,?_,?_,?_⟩
  · intro V hv
    refine ⟨sub _ hv,?_⟩
    rcases mem_insert.mp hv with rfl|f
    · exact ⟨p.count,p.pos⟩
    · exact (b.full _ f).2
  · intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ (mem_biUnion.mpr ⟨U,mem_insert_self _ _,h⟩)
    rcases mem_union.mp (b.cover (mem_sdiff.mpr ⟨hx,h⟩)) with m|m
    · exact mem_union_left _ m
    obtain ⟨V,hv,a⟩ := mem_biUnion.mp m
    exact mem_union_right _ (mem_biUnion.mpr ⟨V,mem_insert_of_mem hv,a⟩)
  · intro V hv
    rcases mem_insert.mp hv with rfl|f
    · exact disjoint_left.mpr fun _ hu ht => (mem_sdiff.mp (b.rest.1 ht)).2 hu
    · exact b.disjoint _ f
  · intro V hv W hw ne x hx y hy
    rcases mem_insert.mp hv with rfl|v
    · rcases mem_insert.mp hw with rfl|w
      · exact (ne rfl).elim
      · exact .inl (first _ w _ hx _ hy)
    · rcases mem_insert.mp hw with rfl|w
      · rw [dist_comm]
        exact .inr (first _ v _ hy _ hx)
      · exact b.sep _ v _ w ne _ hx _ hy
  · intro G hg a lower
    by_cases mem : U ∈ G
    · have gs : G.biUnion id ⊆ S := by
        intro x hx
        obtain ⟨V,hv,f⟩ := mem_biUnion.mp hx
        exact sub _ (hg hv) f
      exact fun W hw size => (lower U mem).trans (p.spaced W (hw.trans gs) size)
    · have gf : G ⊆ F := by
        intro V hv
        rcases mem_insert.mp (hg hv) with rfl|f
        · exact (mem hv).elim
        · exact f
      exact b.spaced G gf a lower

theorem split_exists (pl : 1 < ℓ) (size : S.card ≤ M) :
    ∃ (F : Finset (Finset E)) (T : Finset E), Split S F T ℓ M := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases lt_or_ge S.card ℓ with small|large
    · refine ⟨∅,S,by simp,⟨Subset.refl _,small⟩,by simp,by simp,by simp,?_⟩
      intro G g a _ T t c
      have empty := subset_empty.mp g
      simp [empty] at t
      simp [t] at c
      omega
    obtain ⟨U,p⟩ := child_exists pl large size
    have ne := card_pos.mp ((Nat.zero_lt_of_lt pl).trans_le p.count)
    obtain ⟨F,T,b⟩ := ih (S \ U) (sdiff_ssubset p.sub ne)
      ((card_le_card sdiff_subset).trans size)
    exact ⟨_,_,p.add b⟩

theorem Split.pairwise (s : Split S F T ℓ M) : (F : Set (Finset E)).PairwiseDisjoint id := by
  intro U hu V hv ne
  exact disjoint_left.mpr fun x hx hy => by
    have g := s.sep U hu V hv ne x hx x hy
    rw [dist_self,mul_zero] at g
    exact g.elim (nonneg U).not_gt (nonneg V).not_gt

theorem Split.count (s : Split S F T ℓ M) (sub : G ⊆ F) :
    G.card*ℓ ≤ (G.biUnion id).card := by
  rw [card_biUnion (s.pairwise.subset (coe_subset.mpr sub))]
  calc
    _ = ∑ _U ∈ G, ℓ := by simp
    _ ≤ _ := sum_le_sum fun U hu => (s.full U (sub hu)).2.1

theorem Split.total (s : Split S F T ℓ M) : F.card*ℓ ≤ S.card := by
  refine (s.count (Subset.refl F)).trans (card_le_card ?_)
  intro x hx
  obtain ⟨U,hu,h⟩ := mem_biUnion.mp hx
  exact (s.full U hu).1 h

theorem Split.upper (s : Split S F T ℓ M) (p : Packing E 1 D) (pl : 0 < ℓ) (hu : U ∈ F) :
    U.card ≤ D*ℓ := by
  obtain ⟨x,hx⟩ := card_pos.mp (pl.trans_le (s.full U hu).2.1)
  have f := s.spaced {U} (singleton_subset_iff.mpr hu) (width U) (by simp)
  simp only [singleton_biUnion,id_eq] at f
  exact p ℓ _ (s.full U hu).2.2 x U (fun y hy => (dist_le hy hx).trans_eq (one_mul _).symm) f

end Voronoi.Exponent.Spatial
