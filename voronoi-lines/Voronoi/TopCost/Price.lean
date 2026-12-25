import Voronoi.TopCost.Count

/-!
# A single exponential for a constant pinned test
-/

namespace Voronoi.TopCost

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η : ℝ} {a f g : ℕ → ℕ}
variable {D₁ : Finset S.label → ℝ} {w : Finset S.label → S.label → S.label → ℝ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

/-- The factor j+1 pays for the inner problem on the paths. All other
costs are uniform in j and in the two lengths. -/
theorem price (d : ℕ) (pg : 1 ≤ G) :
    ∃ L, ∀ b J, 0 < b → ∃ f, Rate .height 1 f ∧
      ∀ {S : Sample R3 (some d)} {D₁ : Finset S.label → ℝ}
        {w : Finset S.label → S.label → S.label → ℝ}
        {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p} {j : ℕ},
        (∀ i, Powers.Scan S D₁ w i.val (u i) (v i)) →
        Branches.Inner (fun i : ↥S.M => i.val) u v j → TopRows.PinTest S D₁ w G L b J →
        S.M.card ≤ (support S.M).card * ((j+1)*f (levels S.n)) := by
  obtain ⟨R,k,s⟩ := TopRows.price d (by norm_num : (1:ℝ) ≤ 32) pg
  obtain ⟨n,pack⟩ := Spatial.packing (R3 × ℝ) (64*(8*1+2)^4)
  obtain ⟨m,pk⟩ := Spatial.packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4)
  obtain ⟨l,tree⟩ := Spatial.packing (R3 × ℝ) 32
  refine ⟨n*2,?_⟩
  intro b J pb
  obtain ⟨x,y,t,v,r⟩ := s (n*2) b J pb
  have a : Rate .height 0 (fun h => TopPicks.length l (x h + 1)) :=
    (t.add (.const 1)).mul (.const _)
  exact ⟨_,PathGrid.price n m l a v (.const 1),fun e z p => count k pack pk tree e z (r p)⟩

end
end Voronoi.TopCost
