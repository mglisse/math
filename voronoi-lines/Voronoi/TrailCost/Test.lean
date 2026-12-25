import Voronoi.TrailCost.Lists

/-!
# Charging each pair for its own list of cells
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

def Pays (d F : ℕ) (H : ℝ) (L b J : ℕ) (f : ℕ → ℕ) :=
  ∀ {S : Sample R3 (some d)} {D₁ : Finset S.label → ℝ}
    {w : Finset S.label → S.label → S.label → ℝ} {S₀ : Finset R3} {P : SpatialTree.Levels S₀}
    [Nonempty (Node P)] {u v r : Finset S.label → Node P} {e : Finset S.label → S.label × S.label}
    {z z' : Node P → ℕ} {N : ℕ},
    PathLists.Uses S.M u v r e (TopRows.Record S D₁ w 32) →
    Branches.Tree (Node P) F → Branches.Walks z z' → TopRows.PinTest S D₁ w H L b J →
    f (levels S.n) ≤ N → CellLists.Provides S.M u v e z z' N

theorem price (d F : ℕ) (pg : 1 ≤ H) :
    ∃ L, ∀ b J, 0 < b → ∃ f, Rate .height 1 f ∧ Pays d F H L b J f := by
  obtain ⟨R,k,s⟩ := TopRows.price d (by norm_num : (1:ℝ) ≤ 32) pg
  obtain ⟨n,pack⟩ := Spatial.packing (R3 × ℝ) (64*(8*1+2)^4)
  obtain ⟨m,pk⟩ := Spatial.packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4)
  obtain ⟨l,base⟩ := Spatial.packing (R3 × ℝ) 32
  refine ⟨n*2,?_⟩
  intro b J pb
  obtain ⟨x,y,t,v,r⟩ := s (n*2) b J pb
  have a : Rate .height 0 (fun h => TopPicks.length l (x h + 1)) :=
    (t.add (.const 1)).mul (.const _)
  exact ⟨_,PathLists.price n m F a v (Room.var.add (.const 1)),
    fun used tree ord test => lists k pack pk base used tree ord (r test)⟩

end
end Voronoi.TrailCost
