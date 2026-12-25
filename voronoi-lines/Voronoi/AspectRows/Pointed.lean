import Voronoi.BroadRows.Count
import Voronoi.Aspect.Count

/-!
# From a thin band with one direction to a course
-/

namespace Voronoi.AspectRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Aspect
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem pointed (cfg : Setup c ε η R) (z : CourseCount.Pays d c ε η R)
    (l : 128000000*c ≤ τ) :
    Guard.Bound (χ:=some d) (Pointed τ c) (Rate .height 1) := by
  obtain ⟨q,h⟩ := Aspect.begin_course (χ:=some d) cfg
  refine z (q:=q) ?_ ?_
  · rintro S ⟨a,p,N,u,v⟩ M sub
    exact ⟨a,⟨p.pos,p.size,p.band.sub sub⟩,N,u,fun _ m => v _ (sub m)⟩
  rintro S ⟨a,p,N,u,v⟩ cap bands _
  exact h _ ⟨N,_,beam p l u v,cap,bands⟩

end
end Voronoi.AspectRows
