import Voronoi.PowerRows.Gaps
import Voronoi.ShortRows.Transfer

/-!
# Retaining an explicit integer factor for exact minimizers
-/

namespace Voronoi.PowerRange

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {P : Angles (some d)} {χ : Option ℕ}

theorem transfer {G : ℕ → Sample R3 → Prop}
    (cost : ∃ f, Rate .height 1 f ∧ ∀ S m, G m S →
      S.M.card ≤ (Count.support S.M).card * (m*f (levels S.n))) :
    ∃ C : ℕ,
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    ∀ m : ℕ, Flight.Preserved (G m) M X →
    M.card ≤ m * (M.biUnion fun I => I.powersetCard 2).card * 2^((logStar L.card+2)^C) := by
  obtain ⟨f,s,y⟩ := cost
  obtain ⟨g,b,z⟩ := RadiusBand.cover ((Rate.const 512).mul (s.input RadiusBand.levels_room))
  obtain ⟨C,c⟩ := LocalCosts.single b
  refine ⟨C,?_⟩
  intro L ne dim skew M X m p keep
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact card_pos.mpr ne
  have pair : (Count.support M).card ≤ (M.biUnion fun I => I.powersetCard 2).card :=
    (ContactOrder.supported_le M).trans (card_le_card (by
      intro e a
      simp only [mem_biUnion] at a ⊢
      exact a))
  let w := f (levels (Fintype.card ↥L))
  have small : M.card ≤ 2*(256*((Count.support M).card * (p*w))) := by
    refine ShortRows.mix (fun i l => (m i l).1) ?_
    intro k pk cap B sub ht
    obtain ⟨U,l,r,t,v⟩ := ShortRows.exacts n h sk pk cap m keep sub ht
    let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,U,t⟩
    have d := y S _ v
    exact r.trans (Nat.mul_le_mul_left 256
      (d.trans (Nat.mul_le_mul_right _ (card_le_card (support_mono (l.trans sub))))))
  have e : 512*w ≤ 2^((logStar L.card+2)^C) := (z (Fintype.card_coe L).le).trans (c _)
  exact small.trans ((le_of_eq (show 2*(256*((Count.support M).card*(p*w))) =
    p*(Count.support M).card*(512*w) by ring)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ pair) e))

end
end Voronoi.PowerRange
