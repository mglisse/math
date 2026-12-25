import Voronoi.PathScales.Count

/-!
# A single exponential with a variable number of observations
-/

namespace Voronoi.PathScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {C K G H R : ℝ} {a f g : ℕ → ℕ}
variable {γ : Type} {name : S.label → S.label → γ} {π₀ : γ → S.label}
variable {P₀ : S.label → S.label → Prop} {marks : Finset S.label → Finset γ}
variable {S₀ : Finset R3} {p : SpatialTree.Levels S₀} {u v : ↥S.M → SpatialTree.Node p}

theorem growth (d : ℕ) (pc : 0 ≤ C) (pr : 2 ≤ R) :
    ∃ L, ∀ {a f : ℕ → ℕ}, Rate .height 0 a → Rate .height 1 f →
      ∃ g, Rate .height 1 g ∧ ∀ {S : Sample R3 (some d)}
        {γ : Type} [LinearOrder γ] [Fintype γ] {π₀ : γ → S.label} {name : S.label → S.label → γ}
        {w : Finset S.label → Finset γ} {P₀ : S.label → S.label → Prop},
        Copies.Names S.M π₀ name w → Fintype.card γ ≤ S.n^2 → TwoScales.Placed S C P₀ →
        NodeRows.Test S name (PathLengths.length S P₀) C R (PathGrid.rank (levels S.n)) L
          (a (PathGrid.rank (levels S.n))) (f (PathGrid.rank (levels S.n))) →
        S.M.card ≤ (support S.M).card * g (levels S.n) := by
  obtain ⟨n,pack⟩ := Spatial.packing (R3 × ℝ) (64*(8*1+2)^4)
  obtain ⟨m,pk⟩ := Spatial.packing (R3 × ℝ) (64*(8*(1*(16*R))+2)^4)
  obtain ⟨k,tree⟩ := Spatial.packing (R3 × ℝ) 32
  obtain ⟨_,u,y⟩ := radius d
  refine ⟨n*2,?_⟩
  intro a f v w
  refine ⟨_,PathGrid.price n m k (v.add (.const 1)) w ((Rate.const 113).mul u),?_⟩
  exact fun z c h => count z c pc pr pack pk tree h (y _)

end
end Voronoi.PathScales
