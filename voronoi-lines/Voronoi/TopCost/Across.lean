import Voronoi.TopRows.Price
import Voronoi.Powers.Place
import Voronoi.PathScales.Entries

/-!
# From two-scale paths to separated observations
-/

namespace Voronoi.TopCost

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η : ℝ} {a f g : ℕ → ℕ}
variable {D₁ : Finset S.label → ℝ} {w : Finset S.label → S.label → S.label → ℝ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

theorem across (s : ∀ i, Powers.Scan S D₁ w i.val (u i) (v i)) :
    PathGrid.Across (fun i : ↥S.M => i.val) u v (TopRows.Record S D₁ w 32) := by
  intro i e m
  have h := Sample.hit (S:=S) (mem_occurrences.mpr ⟨i.property,m⟩)
  obtain ⟨A,l,r,j⟩ := (s i).see h
  exact ⟨A,l,r,i.val,j,by linarith only [((s i).first _ h.left).2.1,(u i).pos]⟩

end
end Voronoi.TopCost
