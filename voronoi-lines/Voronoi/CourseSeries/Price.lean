import Voronoi.CourseSeries.Slots

/-!
# One ordinary spatial key for all assignments
-/

namespace Voronoi.CourseSeries

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}
variable {val : Breadth.Value S} {φ : Breadth.Scale}

open Tier

/-- Although the turn criterion may measure distances in stretched
coordinates, the local spatial position uses ordinary contact points. -/
theorem price (cfg : Plan d b J c ε η R H) (q L : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ h (S : Sample R3 (some d))
        {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {val : Breadth.Value S}
        {φ : Breadth.Scale}, Breadth.Course S c ε η R w tag val φ →
        (∀ i ∈ S.M, S.d i ≤ S.r i) →
        ∃ p, RadialKeys.Keys S w η (4000/η) p ∧ LocalKeys.Test S.M p h L (x h) (y h) K := by
  obtain ⟨G,pg,g⟩ := EscapeRows.estimate d (large cfg)
  obtain ⟨x,y,u,v,a⟩ := g L (AnchorRows.slots q (b+1))
    (AnchorRows.cost q (b+1) (J*·) L) (Nat.succ_pos _)
  obtain ⟨K,s,m,n,r,t,j⟩ := RadialKeys.estimate d L cfg.setup.ph cfg.setup.hc pg u v
  refine ⟨K,s,m,n,r,t,?_⟩
  intro h S w tag val φ course tall
  exact j h S w course.lower (a (anchor cfg course tall L) h)

end
end Voronoi.CourseSeries
