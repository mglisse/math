import Voronoi.TopCost.Across

/-!
# A linear bound in the cost at a single cell
-/

namespace Voronoi.TopCost

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η : ℝ} {a f g : ℕ → ℕ}
variable {D₁ : Finset S.label → ℝ} {w : Finset S.label → S.label → S.label → ℝ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

theorem count (pr : 2 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*(8*1+2)^4) n)
    (pk : Spatial.Packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4) m)
    (tree : Spatial.Packing (R3 × ℝ) 32 k)
    (s : ∀ i, Powers.Scan S D₁ w i.val (u i) (v i))
    (inside : Branches.Inner (fun i : ↥S.M => i.val) u v j)
    (test : TopRows.Test S D₁ w 32 R (PathGrid.rank (levels S.n)) (n*2) b J) :
    S.M.card ≤ (support S.M).card *
      ((j+1)*PathGrid.toll n m k (TopPicks.length k (b+1)) J 1 (levels S.n)) := by
  have sm : Fintype.card ↥S.M ≤ 2^(levels S.n) := by
    rw [Fintype.card_coe]
    exact S.size.trans (levels_large _).le
  have eq : (univ : Finset ↥S.M).image (fun i => i.val) = S.M := by
    ext x
    simp
  have d₀ : Fintype.card S.label ≤ 2^levels S.n :=
    PathScales.names (S:=S) (by change S.n ≤ S.n^2; nlinarith [S.positive])
  have p₀ : levels S.n ≤ PathGrid.rank (levels S.n) := by unfold PathGrid.rank; omega
  have pos : 0 < TopPicks.length k (b+1) := by unfold TopPicks.length; positivity
  have h := PathGrid.paths (fun i => (s i).low) (across s)
    (fun i => S.s.size _ i.property) (by omega) (by have := S.small; omega)
    d₀ sm (by linarith only [pr] : 1 ≤ 16*R) pack pk tree pos
    (TopRows.geometric (by norm_num) pr tree test (d₀.trans (Nat.pow_le_pow_right (by decide) p₀)))
    inside
  rw [eq] at h
  exact h.trans (Nat.mul_le_mul_left _ (by
    simpa only [mul_one] using (PathGrid.linear (D:=n) (m:=m) (t:=k)
      (b:=TopPicks.length k (b+1)) (C:=J) (K:=1) (L:=j) (h:=levels S.n))))

end
end Voronoi.TopCost
