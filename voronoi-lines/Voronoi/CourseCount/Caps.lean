import Voronoi.CourseCount.Narrow

/-!
# Handling the large diameters separately
-/

namespace Voronoi.CourseCount

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem all (cfg : Plan d b j c ε η R H) (cap : c ≤ D₀.c)
    (stable : Stable P) (t : Supplies P c ε η R q) : Guard.Bound P (Rate .height 1) := by
  obtain ⟨K,y⟩ := narrow cfg cap stable t
  refine BandCost.pair y (WideRows.samples _ K) ?_
  intro S w
  let f := fun i => decide (K*S.d i ≤ S.r i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  by_cases z : f i = true
  · exact .inl ⟨stable _ w _ sub,fun _ m => of_decide_eq_true ((eq _ m).trans z)⟩
  exact .inr (fun _ m => (lt_of_not_ge (fun e => z
    ((eq _ m).symm.trans (decide_eq_true e)))).le)

end
end Voronoi.CourseCount
