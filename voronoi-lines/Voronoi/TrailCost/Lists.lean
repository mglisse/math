import Voronoi.TopCost.Price
import Voronoi.PathLists.Cost
import Voronoi.TrailRows.Return

/-!
# Upper scales tested on paths with a cell specified for each mark
-/

namespace Voronoi.TrailCost

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a f g : ℕ → ℕ}
variable {D₁ p t : Finset S.label → ℝ} {w : Finset S.label → S.label → S.label → ℝ}
variable {S₀ : Finset R3} {P : SpatialTree.Levels S₀} {u v r : Finset S.label → Node P}
variable {e : Finset S.label → S.label × S.label} {z z' : Node P → ℕ}
variable {guard₀ : Finset S.label → S.label → S.label → Prop} {P₀ : Stations.Data S.label}

theorem lists [Nonempty (Node P)] (pr : 2 ≤ R)
    (pack : Spatial.Packing (R3 × ℝ) (64*(8*1+2)^4) n)
    (pk : Spatial.Packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4) m)
    (base : Spatial.Packing (R3 × ℝ) 32 k)
    (used : PathLists.Uses S.M u v r e (TopRows.Record S D₁ w 32))
    (tree : Branches.Tree (Node P) F) (ord : Branches.Walks z z')
    (test : TopRows.Test S D₁ w 32 R (levels S.n+1) (n*2) b J)
    (low : PathLists.toll n m F (TopPicks.length k (b+1)) J (levels S.n+1) ≤ N) :
    CellLists.Provides S.M u v e z z' N := by
  have sm : S.M.card*2 ≤ 2^(levels S.n+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (S.size.trans (levels_large _).le)
  have size : Fintype.card S.label ≤ 2^(levels S.n+1) :=
    (PathScales.names (S:=S) (by change S.n ≤ S.n^2; nlinarith [S.positive])).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have pos : 0 < TopPicks.length k (b+1) := by unfold TopPicks.length; positivity
  exact PathLists.files used tree ord sm size (by linarith only [pr] : 1 ≤ 16*R) pack pk pos
    (TopRows.geometric (by norm_num) pr base test size) low

end
end Voronoi.TrailCost
