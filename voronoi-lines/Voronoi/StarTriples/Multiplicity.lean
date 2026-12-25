import Voronoi.LocalGrid.Stars
import Voronoi.Compression.Groups

/-!
# Bounded repetitions of each label at a vertex
-/

namespace Voronoi.StarTriples

open Finset Endpoint Log Log.Cut Log.Cut.Overlap Compression
open scoped Classical
noncomputable section

variable {Z α β ι : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b : ℕ} {a : Bool} {e x y z : Z} {j : β}
variable {P Q : ι → Z → Z → Prop} {U W : Finset ι}

/-- Vertices can be copies of the original labels. Across a vertex the
matching label stays fixed. At most L edges lead to any one partner label. -/
structure Bounded (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) (L : ℕ) : Prop where
  fixed : ∀ a, ∀ ⦃x y⦄, x ∈ E → y ∈ E → V a x = V a y → side a (l x) = side a (l y)
  limit : ∀ a j h, (E.filter fun z => V a z = j ∧ l z = h).card ≤ L

theorem Bounded.sub (g : Bounded V l E L) (s : H ⊆ E) : Bounded V l H L :=
  ⟨fun a _ _ m n => g.fixed a (s m) (s n),
    fun _ _ _ => (card_le_card (filter_subset_filter _ s)).trans (g.limit _ _ _)⟩

theorem Bounded.one (g : Bounded V l E L) (a : Bool) (s : H ⊆ E)
    (star : ∀ e ∈ H, V a e = j)
    (same : ∀ e ∈ H, ∀ x ∈ H, l e = l x) : H.card ≤ L := by
  rcases H.eq_empty_or_nonempty with h|⟨x,m⟩
  · simp [h]
  exact (card_le_card (fun e he => mem_filter.mpr ⟨s he,star e he,same e he x m⟩)).trans
    (g.limit a j (l x))

theorem from_tags [Fintype Z] [LinearOrder ι] {f : Z → LocalGrid.Name α ι}
    (c : LocalGrid.CopiesAt f V L) :
    Bounded V (labels ∘ f) univ L := by
  refine ⟨?_,?_⟩
  · intro a x y _ _ h
    have q := congrArg Prod.fst (c.tags a x y h)
    cases a <;> exact q
  intro a j h
  let R := univ.filter fun z => V a z = j ∧ (labels ∘ f) z = h
  rcases R.eq_empty_or_nonempty with u|⟨z,m⟩
  · change R.card ≤ _
    simp [u]
  have r := (mem_filter.mp m).2.1
  refine (card_le_card_of_injOn f ?_ ?_).trans (c.stars a z a (side a (f z)) h)
  · intro x hx
    obtain ⟨_,v,w⟩ := mem_filter.mp hx
    have eq := v.trans r.symm
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,eq⟩),c.tags a x z eq,w⟩
  intro x hx y hy d
  exact c.unique a x y ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm) d

end
end Voronoi.StarTriples
