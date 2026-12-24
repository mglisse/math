import Voronoi.Shadow.Strict
import Voronoi.Exposure.Payment

/-!
# From tested triples alone to all three counts on arbitrary lines
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

def fee (d : ℕ) := 1+256*(d+(36*d)^2)+256*(d+(36*d)^2)

omit [LinearOrder α] in
theorem exact_sets (g : TripleCost n d)
    (p : 1 ≤ Fintype.card α) (bound : Fintype.card α ≤ n)
    (f : Skew L) (pos : 1 ≤ k) (cap : k ≤ 2) :
    (realized L k).card ≤ 256*(d+(36*d)^2) * (Fintype.card α)^2 := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact (g.exact p bound f (realized_family L k) pos cap).trans (Nat.mul_le_mul_left _
    ((support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])))

theorem generic : ∃ K : ℕ, 1 ≤ K ∧
    ∀ n d, TripleCost n d → GenericCost n (K * fee d) := by
  obtain ⟨K,p,h⟩ := feature_factor
  refine ⟨K,p,?_⟩
  intro n d g ι _ q u F f
  obtain ⟨_,w⟩ := h q F f
  rw [card_features] at w
  have b := Nat.add_le_add (Nat.add_le_add (le_refl ((Fintype.card ι)^2))
    (exact_sets g q u f.skew (k:=1) le_rfl (by decide)))
    (exact_sets g q u f.skew (k:=2) (by decide) le_rfl)
  exact (w.trans (Nat.mul_le_mul_right _ b)).trans_eq (by unfold fee; ring)

theorem fee_bound (d : ℕ) : fee d ≤ 10^6 * (d+1)^2 := by
  unfold fee
  nlinarith only [Nat.zero_le d,Nat.zero_le (d^2)]

/-- The factor d is the allowance per pair for triples with the tests
in Germ.Tested. The assumption is used on inputs of size at most n. -/
theorem transfer :
    ∃ K : ℕ, 0 < K ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    ∀ d : ℕ, TripleCost L.card d →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      (lineDiagram L).ncard + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        K * (d+1)^2 * L.card^2 := by
  obtain ⟨K,p,h⟩ := generic
  obtain ⟨B,q,t⟩ := Germ.transfer
  refine ⟨B*K*10^6,by positivity,?_⟩
  intro L l m d g
  have one : 1 ≤ K*fee d := Nat.mul_pos p (by unfold fee; omega)
  have pay : (36*d)^2 ≤ K*fee d := (show (36*d)^2 ≤ fee d by unfold fee; omega).trans
    (Nat.le_mul_of_pos_left _ p)
  obtain ⟨a,b,c,z⟩ := t L l m _ one (h _ _ g) (g.large pay)
  refine ⟨a,b,c,z.trans ?_⟩
  exact (Nat.mul_le_mul_left B (Nat.mul_le_mul_right (L.card^2)
    (Nat.mul_le_mul_left K (fee_bound d)))).trans_eq (by ring)

end
end Voronoi.Shadow
