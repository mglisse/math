import Voronoi.Tickets.Keys

/-!
# Charging greedily formed rows to an initial partition
-/

namespace Voronoi.Merger

open Finset
open scoped Classical
noncomputable section


variable {ι β τ : Type} [LinearOrder τ] {I : Finset ι}
variable {D : ι → τ} {R : ι → ι → Prop} {u : ι → ι} {i j : ι}

/-- The selected center for each mark has no larger scale. A mark
assigned to a later center failed the earlier center's admission test. -/
structure Centers (I : Finset ι) (D : ι → τ) (R : ι → ι → Prop) (u : ι → ι) : Prop where
  mem : ∀ i ∈ I, u i ∈ I
  fixed : ∀ i ∈ I, u (u i) = u i
  small : ∀ i ∈ I, D (u i) ≤ D i
  cover : ∀ i ∈ I, R (u i) i
  misses : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → u i ≠ u j →
    (D (u i) ≤ D (u j) ∧ ¬ R (u i) j) ∨ (D (u j) ≤ D (u i) ∧ ¬ R (u j) i)

theorem Centers.paid [DecidableEq ι] [DecidableEq β] (a : Centers I D R u)
    (k : ι → β) (h : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → k i = k j → R i j) :
    (I.image u).card ≤ (I.image k).card := by
  have x : Set.InjOn k (↑(I.image u) : Set ι) := by
    intro i mi j mj e
    obtain ⟨i,p,rfl⟩ := mem_image.mp mi
    obtain ⟨j,q,rfl⟩ := mem_image.mp mj
    by_contra v
    have z := a.misses (a.mem _ p) (a.mem _ q)
    rw [a.fixed _ p,a.fixed _ q] at z
    rcases z v with b|b
    · exact b.2 (h (a.mem _ p) (a.mem _ q) e)
    exact b.2 (h (a.mem _ q) (a.mem _ p) e.symm)
  rw [←card_image_iff.mpr x]
  exact card_le_card (image_mono k (image_subset_iff.mpr a.mem))

end
end Voronoi.Merger
