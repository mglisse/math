import Voronoi.Easy.Color
import Voronoi.Ranges.Majorant

/-!
# A hereditarily small cost on the easy part of the shadow
-/

namespace Voronoi.Easy

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Bisectors Links
open scoped Classical
noncomputable section

variable {α : Type} {L : α → Site R3} {S T W : Finset α} {i j k l : α}
variable {Y : R3} {d h : ℝ} {a b x y : Site R3}
variable [LinearOrder α] [Fintype α] {M F G : Finset (Finset α)}
variable {X : Finset α → R3} {c : α → Fin 4} {e : α × α}
variable {n m r s p D : ℕ} {f : ℕ → ℕ}

open Exponent.Budget Orders Agreement

theorem light (h : Tested L M X c) (l : Arbitrary.Distinct L) (a : Fintype.card α ≤ n)
    (v : Guard.Pays (χ:=some Germ.limit) Admissible f)
    (bound : ∀ h ≤ levels n, f h ≤ D) : Light M (good L M X) (4*D) := by
  refine ⟨filter_subset _ _,?_⟩
  intro F u
  let G (b : Fin 4) := F ∩ faces M c b
  have cov : F ⊆ univ.biUnion G := by
    intro T m
    obtain ⟨b,i,q⟩ := mem_biUnion.mp (Shadow.cover M c (mem_filter.mp (u m)).1)
    exact mem_biUnion.mpr ⟨b,i,mem_inter.mpr ⟨m,q⟩⟩
  have bill (b : Fin 4) : (G b).card ≤ D*(support F).card := by
    have r : G b ⊆ F := inter_subset_left
    have t : G b ⊆ faces M c b := inter_subset_right
    obtain ⟨Y,y,s⟩ := colored h (r.trans u) t
    have miss : ∀ T ∈ G b, b ∉ T.image c := fun _ m => (mem_filter.mp (t m)).2
    have size : (univ.erase b).card = 1+2 := by rw [card_erase_of_mem (mem_univ b)]; simp
    exact (charge y s (erased y miss) size l a v bound).trans
      (Nat.mul_le_mul_left _ (card_le_card (support_mono r)))
  exact (((card_le_card cov).trans card_biUnion_le).trans
    (sum_le_card_nsmul _ _ _ (fun b _ => bill b))).trans_eq (by simp [mul_assoc])

theorem allowance (r : ℕ) :
    ∃ f, Bound r f ∧ ∀ n : ℕ, ∀ {α : Type} [LinearOrder α] [Fintype α],
      Fintype.card α ≤ n → ∀ L : α → Site R3, Arbitrary.Distinct L →
      ∀ M X c, Tested L M X c → Light M (good L M X) (f n) := by
  obtain ⟨g,b,c⟩ := payment r (some Germ.limit)
  obtain ⟨k,w⟩ := b.power_bound
  have u := (((Bound.step r).add (Bound.const 2)).pow k).input Ranges.height
  refine ⟨_,(Bound.const 4).mul u,?_⟩
  intro n α _ _ q L l M X c₀ t
  apply light t l q (f:=g) c
  intro h e
  exact (w h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Ranges.steps_mono r e) _) _)

end
end Voronoi.Easy
