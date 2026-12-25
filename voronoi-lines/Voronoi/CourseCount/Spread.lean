import Voronoi.CourseCount.Choose
import Voronoi.Breadth.Begin

/-!
# A sufficient fixed angle between a chord and all the lines
-/

namespace Voronoi.CourseCount

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

theorem spread (cfg : Setup c ε η R) (z : Pays d c ε η R)
    (a : 0 < τ) (l : 1000*c ≤ τ^2) (u : 200*c ≤ τ) :
    Guard.Bound (χ:=some d) (fun S => Spread S τ ∧ Aligned S c) (Rate .height 1) := by
  obtain ⟨q,h⟩ := begin_course (χ:=some d) cfg
  refine z (q:=q) ?_ ?_
  · rintro S ⟨p,r⟩ M sub
    exact ⟨fun _ m => p _ (sub m),fun _ m _ b _ n _ y => r _ (sub m) _ b _ (sub n) _ y⟩
  rintro S ⟨p,r⟩ v f g
  exact h _ ⟨r,v,f,g,far p r a cfg.pos l u⟩

end
end Voronoi.CourseCount
