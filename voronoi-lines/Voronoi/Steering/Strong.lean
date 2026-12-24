import Voronoi.Steering.Choice
import Voronoi.Steering.Narrow

/-!
# The strong end is selected before the later observation is known
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


structure Strong (f : Frame R3) (X : Sphere u) (v : Site R3) (G K γ : ℝ) : Prop where
  wide : 10^6 * X.len v ≤ length X v G K
  actual : length X v G K * K ≤ 2*‖perp v X.q‖
  direction : Faces f (perp v X.q) γ

namespace Scale
variable (s : Scale X v G K)
include s

theorem ends (p : Pair X Y G) (x : Cap f X) (r : rate X v ≤ 100 * K)
    (z : |γ| = 1) :
    length X v G K ≤ 10^6 * X.len v ∨ Strong f X v G K γ ∨ Strong f Y u G K γ := by
  rcases le_total (length X v G K) (10^6 * X.len v) with a|a
  · exact Or.inl a
  refine Or.inr ?_
  rcases s.either p a x r z with b|b
  · exact Or.inl ⟨a,(s.field p a).1,b⟩
  have c := a
  rw [p.same,p.equal] at c
  exact Or.inr ⟨c,((p.scale s).field p.swap c).1,b⟩

theorem local_apply (x : Cap f X) (a : Cap f A)
    (z : |ε| = 1) (obs : A.Safe v) (h : Directed X A v K ε)
    (room : b ≤ reach X A v K)
    (turns : 0 ≤ γ*(coord f A.n - coord f X.n))
    (big : rate X v ≤ 6*K*turn X A) :
    Applies X v (length X v G K) ε (Strong f X v G K γ) A.q b := by
  apply s.apply_test z obs h room
  exact fun g => s.force x a g.wide g.actual g.direction turns big

end Scale

end
end Voronoi.Steering
