import Voronoi.Shadow.Records

/-!
# Exact winners satisfy the tests without exceptional centers
-/

namespace Voronoi.Shadow

open Finset Exponent Exponent.Count Nearest Arbitrary
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] {M U : Finset (Finset α)}
variable {m n d k : ℕ} {S T V : Finset α} {e : α × α}
open Germ
variable [Fintype α] {L : α → Site R3} {X : Finset α → R3} {c : α → Fin 4}

omit [LinearOrder α] [Fintype α] in
theorem unique {X : R3} (f : Exact L S X) (g : Exact L T X) : S = T := by
  ext i
  exact (f i).trans (g i).symm

theorem imply {X : R3} (h : Exact L S X)
    (inj : Set.InjOn c (S : Set α)) {i j : α} (a : i ∈ S) (b : j ∈ S)
    (keep : ∀ l ∈ V, c l = c i ∨ c l = c j) :
    Exposed L (V ∩ winners L X) X i j := by
  refine ⟨0,by simp,?_⟩
  intro l m u v
  obtain ⟨q,r⟩ := mem_inter.mp m
  have t : l ∈ S := (h l).mpr ((exact_winners L X l).mp r)
  rcases keep _ q with o|o
  · exact (u (inj t a o)).elim
  exact (v (inj t b o)).elim

theorem exact_four (f : Skew L) (s : Colored L M 2) :
    Tested L M s.center s.color := by
  refine ⟨s.size,s.inj,?_,?_,?_,?_⟩
  · intro U u i m
    exact (s.mark U u).wins.win m
  · intro U u i _ j _ ne
    exact f.feet ne _
  · intro U u V v e _ _ _ _ _ _ _
    exact unique (s.mark U u).wins (by rw [e]; exact (s.mark V v).wins)
  intro S
  refine ⟨∅,by simp,?_⟩
  intro W w _ i a j b _ _ _ z
  convert imply (s.mark W w).wins (s.inj W w) a b z using 1
  congr 2
  exact Subsingleton.elim _ _

theorem exact_three (f : Skew L) (s : Colored L M 1) :
    ∃ c : α → Fin 4, Triangle L M s.center c := by
  let c : α → Fin 4 := fun i => (s.color i).castSucc
  have inj (W) (m₀ : W ∈ M) : Set.InjOn c (W : Set α) :=
    fun _ mi _ mj e => s.inj W m₀ mi mj (Fin.castSucc_injective _ e)
  refine ⟨c,s.size,inj,?_,?_,?_,?_⟩
  · intro U u i m
    exact (s.mark U u).wins.win m
  · intro U u i _ j _ ne
    exact f.feet ne _
  · intro U u V v e _ _ _ _ _ _ _
    exact unique (s.mark U u).wins (by rw [e]; exact (s.mark V v).wins)
  intro S
  refine ⟨∅,by simp,?_⟩
  intro W w _ i a j b _ _ _ z
  exact imply (s.mark W w).wins (inj W w) a b z

theorem TripleCost.exact (g : TripleCost n d)
    (p : 1 ≤ Fintype.card α) (bound : Fintype.card α ≤ n)
    (f : Skew L) (h : Family L M k) (pos : 1 ≤ k) (cap : k ≤ 2) :
    M.card ≤ 256*(d+(36*d)^2)*(support M).card := by
  obtain ⟨U,u,b,⟨s⟩⟩ := h.retain f cap
  have dist : Distinct L := fun i j ne Y eq => (f.feet ne Y eq).elim
  apply b.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card (support_mono u)))
  interval_cases k
  · obtain ⟨c,a⟩ := exact_three f s
    exact (g p bound L dist U _ c a).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  exact (g.four p bound dist (exact_four f s)).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

end
end Voronoi.Shadow
