import Voronoi.TrailCost.Budget

/-!
# Recording one intermediate node for each pair request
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

theorem Available.get [Nonempty (Node P)] (a₀ : Available d F m δ f)
    (pc : c ≤ δ) (ready : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η R p t P₀)
    (jump : TrailRows.Returns S D₁ guard₀ t m)
    (left : ∀ i ∈ S.M, u i ≤ r i) (right : ∀ i ∈ S.M, r i ≤ v i)
    (data : ∀ i ∈ S.M, guard₀ i (e i).1 (e i).2 ∧
      TwoScales.Entry S i (e i).1 (e i).2 32 (Tilted.scale S i (e i).1 (e i).2) (r i) ∧
      D₁ i ≤ 32*(u i).radius)
    (tree : Branches.Tree (Node P) F) (ord : Branches.Walks z z')
    (low : f (levels S.n) ≤ N) : CellLists.Provides S.M u v e z z' N := by
  refine a₀ pc ready jump (r:=r) ⟨left,right,?_⟩ tree ord low
  intro i m₀
  obtain ⟨g,b,h⟩ := data i m₀
  refine ⟨i,?_,h⟩
  rw [TrailRows.mask,if_pos g]
  exact b

end
end Voronoi.TrailCost
