import Voronoi.TrailCost.Test

/-!
# A uniform list bound whenever an upper scale is recovered within a fixed number of steps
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

def Available (d F m : ℕ) (δ : ℝ) (f : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {D₁ : Finset S.label → ℝ}
    {A : Finset S.label → S.label → S.label → Prop} {p t : Finset S.label → ℝ}
    {P₀ : Stations.Data S.label} {c ε η R : ℝ} {S₀ : Finset R3} {P : SpatialTree.Levels S₀}
    [Nonempty (Node P)] {u v r : Finset S.label → Node P} {e : Finset S.label → S.label × S.label}
    {z z' : Node P → ℕ} {N : ℕ},
    c ≤ δ → Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η R p t P₀ →
    TrailRows.Returns S D₁ A t m →
    PathLists.Uses S.M u v r e (TopRows.Record S D₁ (TrailRows.mask S A) 32) →
    Branches.Tree (Node P) F → Branches.Walks z z' →
    f (levels S.n) ≤ N → CellLists.Provides S.M u v e z z' N

theorem available (cfg : StationRows.Setup d b J H G δ) (F m : ℕ) :
    ∃ f, Rate .height 1 f ∧ Available d F m δ f := by
  let R := max H (10^30)
  have s : StationRows.Setup d b J R G δ :=
    ⟨cfg.rows,cfg.big.trans (le_max_left ..),cfg.margin.trans (le_max_left ..),cfg.test⟩
  obtain ⟨L,h⟩ := price d F (by linarith only [s.big] : 1 ≤ R)
  obtain ⟨a,t,v⟩ := h (ShortCore.span (TopPins.slots b) m) (TopPins.cost b J L)
    (by unfold ShortCore.span; omega)
  exact ⟨a,t,fun pc ready jump used tree ord =>
    v used tree ord (TrailRows.test s pc (le_max_right ..) ready jump L)⟩

end
end Voronoi.TrailCost
