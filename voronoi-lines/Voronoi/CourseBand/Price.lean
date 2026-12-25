import Voronoi.CourseBand.Refine

/-!
# Single exponential cost for a monotone turn criterion
-/

namespace Voronoi.CourseBand

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps CourseRows LocalKeys Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}
variable {p : Finset S.label → R3 × ℝ} {M₀ : Finset (Finset S.label)}
variable {D₀ : DiameterRows.Scheme d}

open Budget

/-- One spatial key and, in each fiber, either the actual diameter
test or the band order on marks with enlarged diameters. -/
theorem price (cfg : Plan d b J c ε η R H) (q : ℕ) (D₀ : DiameterRows.Scheme d) :
    Guard.Bound (χ:=some d) (fun S =>
      Breadth.Track S c ε η R q ∧ EqualBoxes.Tall D₀ S ∧ ∀ i ∈ S.M, S.d i ≤ S.r i)
      (Rate .height 1) := by
  obtain ⟨L,h⟩ := LocalMount.price d EqualBoxes.Space
  obtain ⟨K,_,x,y,u,v,test⟩ := CourseSeries.price cfg q L
  have g : 1 ≤ gap D₀ K := by linarith only [big D₀ K]
  obtain ⟨f,s,r⟩ := h g ((Rate.const (length D₀ q b)).add u)
    ((Rate.const (cost D₀ q b J L)).add v)
  refine ⟨f,s,?_⟩
  rintro S ⟨⟨w,tag,val,φ,t⟩,high,tall⟩
  obtain ⟨p,key,z⟩ := test (levels S.n) S t tall
  exact r S (position_of cfg key t high tall z)

end
end Voronoi.CourseBand
