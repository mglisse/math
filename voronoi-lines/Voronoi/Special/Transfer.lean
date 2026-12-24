import Voronoi.Special.Count
import Voronoi.Flight.Transfer

/-!
# A natural number bound for arbitrary prescribed exact centers
-/

namespace Voronoi.Special

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section


open Tier Transverse ContactOrder

theorem transfer {G : Sample R3 → Prop} (cost : Guard.Bound G (Rate .height 2)) :
    ∃ C : ℕ,
    ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (L : Set (AffineSubspace ℝ R3)).Pairwise
      (fun i j => Disjoint (i : Set R3) (j : Set R3) ∧ ¬i.Parallel j) →
    ∀ M : Finset (Finset ↥L), ∀ X : Finset ↥L → R3,
    (∀ I ∈ M, (I.card = 3 ∨ I.card = 4) ∧ ∀ i : L, i ∈ I ↔ i.val ∈ nearestLines L (X I)) →
    Flight.Preserved G M X →
    M.card ≤ (M.biUnion fun I => I.powersetCard 2).card * 2^2^((Towers.logStar L.card+2)^C) := by
  obtain ⟨f,p,t⟩ := cost
  have room : Room levels :=
    ((Room.var.power (.const 4)).add (.const 1)).mono
      (fun _ => Nat.succ_le_succ (Nat.log_le_self ..))
  obtain ⟨C,v⟩ := ((Rate.const 512).mul (p.input room)).two
  refine ⟨C,?_⟩
  intro L ne dim skew M X exacts keep
  choose A h using fun i : L => Lines.realization (dim i i.property)
  have sk := ContactOrder.skew h skew
  letI : LinearOrder ↥L := LinearOrder.lift' (Fintype.equivFin ↥L) (Fintype.equivFin ↥L).injective
  have n : 1 ≤ Fintype.card ↥L := by rw [Fintype.card_coe]; exact card_pos.mpr ne
  have pair : (Count.support M).card ≤ (M.biUnion fun I => I.powersetCard 2).card :=
    (ContactOrder.supported_le M).trans (card_le_card (by
      intro e a
      simp only [mem_biUnion] at a ⊢
      exact a))
  let J := (M.biUnion fun I => I.powersetCard 2).card
  have pay : (M.card : ℝ) ≤ 2*((J * (256*f (levels L.card)) : ℕ) : ℝ) := by
    apply ContactOrder.mix (p:=fun k I => I.card = k+2) (fun i l => (exacts i l).1)
      (fun _ _ _ a => a)
    intro k pk cap B sub ht
    have choose (i) (m : i ∈ B) :
        i.card = k+2 ∧ ∃ Y r d, Mark A i Y r d ∧ Y = X i := by
      have l := ht i m
      have b : Exact A i (X i) := fun x => ((exacts i (sub m)).2 x).trans
        ((Lines.nearest_iff h x).trans (Nearest.exact_winners A (X i) x))
      have z : Leads none A i (X i) := b
      obtain ⟨r,d,w⟩ := z.mark (fun _ _ _ _ ne => sk.feet ne _) (by omega)
      exact ⟨l,X i,r,d,w,rfl⟩
    obtain ⟨U,u,many,s,w⟩ := color_marks (Q:=fun i Y _ => Y = X i) sk cap choose
    let S : Sample R3 := ⟨↥L,n,A,sk,k,pk,cap,U,s⟩
    have g : G S := keep n A h sk k pk cap U (u.trans sub) s w
    have size := (t S g).trans (Nat.mul_le_mul_right _
      ((card_le_card (support_mono (u.trans sub))).trans pair))
    have z : B.card ≤ J * (256*f (levels L.card)) := by
      have h := many.trans (Nat.mul_le_mul_left 256 size)
      change B.card ≤ 256 * (J * f (levels (Fintype.card ↥L))) at h
      rw [Fintype.card_coe] at h
      exact h.trans_eq (by ring)
    exact_mod_cast z
  have z : M.card ≤ 2 * (J * (256*f (levels L.card))) := by exact_mod_cast pay
  exact z.trans ((by ring : 2 * (J * (256*f (levels L.card))) =
    J * (512*f (levels L.card))).le.trans (Nat.mul_le_mul_left _ (v _)))

end
end Voronoi.Special
