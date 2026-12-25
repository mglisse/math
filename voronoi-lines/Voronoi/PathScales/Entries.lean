import Voronoi.PathScales.Radius
import Voronoi.PathLengths.Cost
import Voronoi.PathGrid.Price

/-!
# One node on the path for each named pair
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

open Transverse TwoScales

theorem covers [LinearOrder γ] (a : Copies.Names S.M π₀ name marks)
    (low : Along S P₀ (ShortPairs.length S) C u v)
    (high : Along S (fun x y => ¬P₀ x y) (fun i _ _ => S.d i) C u v) :
    PathGrid.Covers (fun i : ↥S.M => marks i.val) u v
      (NodeRows.Allowed S (PathLengths.length S P₀) C π₀ name) := by
  intro i e m
  have b := a.pair _ i.property _ m
  have hit := Sample.hit (S:=S) (mem_occurrences.mpr ⟨i.property,b.1⟩)
  by_cases z : P₀ (π₀ e.1) (π₀ e.2)
  · obtain ⟨A,l,r,j⟩ := low _ _ _ hit z
    refine ⟨A,l,r,b.2,i.val,?_⟩
    simpa only [PathLengths.length,if_pos z] using j
  obtain ⟨A,l,r,j⟩ := high _ _ _ hit z
  refine ⟨A,l,r,b.2,i.val,?_⟩
  simpa only [PathLengths.length,if_neg z] using j

theorem names [Fintype γ] (a : Fintype.card γ ≤ S.n^2) :
    Fintype.card γ ≤ 2^levels S.n :=
  a.trans ((Nat.pow_le_pow_right S.positive (by decide : 2 ≤ 4)).trans (levels_large _).le)

end
end Voronoi.PathScales
