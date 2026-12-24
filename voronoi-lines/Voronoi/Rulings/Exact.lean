import Voronoi.Easy

/-!
# Using the isolated quartet estimate at generic inputs
-/

namespace Voronoi.Rulings

open Finset Exponent Exponent.Count Nearest Arbitrary Shadow Germ Easy
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [LinearOrder α] {L : α → Site R3}
variable {M : Finset (Finset α)} {X : Finset α → R3} {c : α → Fin 4}
variable {r n d q k m : ℕ} {f g : ℕ → ℕ}

omit [LinearOrder α] [Fintype α] in
theorem isolation (u : Generic L) (s : Colored L M 2) : Links.IsolatedAt L M s.center := by
  intro T t
  have p : Exact L T (s.center T) := (s.mark T t).wins
  exact isolated_four (u.regular p) p.tied (s.size T t)

theorem exact_sets (g : TripleCost n d) (v : QuartetCost n q)
    (p : 1 ≤ Fintype.card α) (bound : Fintype.card α ≤ n)
    (u : Generic L) (h : Family L M k) (pos : 1 ≤ k) (cap : k ≤ 2) :
    M.card ≤ 256*(d+q)*(support M).card := by
  obtain ⟨U,l,b,⟨s⟩⟩ := h.retain u.skew cap
  have dist : Distinct L := fun i j ne Y eq => (u.skew.feet ne Y eq).elim
  apply b.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card (support_mono l)))
  interval_cases k
  · obtain ⟨c,a⟩ := exact_three u.skew s
    exact (g p bound L dist U _ c a).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact (v p bound L dist U _ _ (exact_four u.skew s) (isolation u s)).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

omit [LinearOrder α] in
theorem full (g : TripleCost n d) (v : QuartetCost n q)
    (p : 1 ≤ Fintype.card α) (bound : Fintype.card α ≤ n)
    (u : Generic L) (pos : 1 ≤ k) (cap : k ≤ 2) :
    (realized L k).card ≤ 256*(d+q) * (Fintype.card α)^2 := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  exact (exact_sets g v p bound u (realized_family L k) pos cap).trans (Nat.mul_le_mul_left _
    ((support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])))

theorem generic : ∃ K : ℕ, 1 ≤ K ∧
    ∀ n d q, TripleCost n d → QuartetCost n q → GenericCost n (K * (1+512*(d+q))) := by
  obtain ⟨K,p,h⟩ := feature_factor
  refine ⟨K,p,?_⟩
  intro n d q g v ι _ l u F f
  obtain ⟨_,w⟩ := h l F f
  rw [card_features] at w
  have b := Nat.add_le_add (Nat.add_le_add (le_refl ((Fintype.card ι)^2))
    (full g v l u f (k:=1) le_rfl (by decide)))
    (full g v l u f (k:=2) (by decide) le_rfl)
  exact (w.trans (Nat.mul_le_mul_right _ b)).trans_eq (by ring)

end
end Voronoi.Rulings
