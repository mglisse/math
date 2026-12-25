import Voronoi.TransverseRows.Caps

/-!
# Removing the lower bound on the relative radius
-/

namespace Voronoi.TransverseRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem full (hereditary : ∀ S, P S → ∀ M (m : M ⊆ S.M), P (S.within M m))
    (p : Guard.Bound (fun S => P S ∧ Prepared D₀ H J S) (Rate .height 1)) :
    Guard.Bound P (Rate .height 1) := by
  obtain ⟨K,y⟩ := caps hereditary p
  refine BandCost.pair y (WideRows.samples _ K) ?_
  intro S w
  let f := fun i => decide (K*S.d i ≤ S.r i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨hereditary _ w _ sub,fun _ m => of_decide_eq_true ((eq _ m).trans z)⟩
  exact .inr (fun _ m => (lt_of_not_ge (fun e => z
    ((eq _ m).symm.trans (decide_eq_true e)))).le)

theorem exposed (d : ℕ) (pa : 0 < A) :
    Guard.Bound (χ:=some d) (Nearby.Turning A) (Rate .height 1) := by
  obtain ⟨D₀⟩ := DiameterRows.build d
  obtain ⟨_,u⟩ := price D₀ pa
  exact full (fun _ h _ m => h.sub m) u

end
end Voronoi.TransverseRows
