import Voronoi.ShortRows.Exact

/-!
# Transferring a single exponential per pair to affine subspaces
-/

namespace Voronoi.ShortRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {χ : Option ℕ}

open Towers

theorem transfer {G : Sample R3 → Prop} (cost : Guard.Bound G (Rate .height 1)) :
    ∃ C : ℕ,
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    Flight.Preserved G M X →
    M.card ≤ (M.biUnion fun I => I.powersetCard 2).card * 2^((logStar L.card+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.count cost
  refine ⟨C+1,?_⟩
  intro L ne dim skew M X m keep
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact card_pos.mpr ne
  have pair : (Count.support M).card ≤ (M.biUnion fun I => I.powersetCard 2).card :=
    (ContactOrder.supported_le M).trans (card_le_card (by
      intro e a
      simp only [mem_biUnion] at a ⊢
      exact a))
  have z : M.card ≤ 2*((Count.support M).card * 2^((logStar L.card+2)^C)) := by
    refine mix (fun i l => (m i l).1) ?_
    intro k pk cap B sub ht
    have d := c L.card n (Fintype.card_coe L).le A sk k pk cap B
      (exacts n h sk pk cap m keep sub ht)
    exact d.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  rw [mul_left_comm] at z
  exact z.trans (Nat.mul_le_mul pair (twice ..))

end
end Voronoi.ShortRows
