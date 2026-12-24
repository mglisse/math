import Voronoi.Lever.Weight

/-!
# The interior observation fits the smaller scale
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem Compare.fit (g : Compare A v w ε α) (x : Long A v ε d)
    (j : Long E w ε D) (k : Long F w ε R)
    (b : Between E.n A.n F.n) (a : 0 < α) (l : D ≤ W) (r : R ≤ W)
    (t : ‖F.q-E.q‖ ≤ 10*W)
    (m : 400*|A.shift E.q| ≤ A.r*α)
    (q : -(ε*A.shift E.q) ≤ d/1000+100*W) (o : A.Safe w) :
    d ≤ 8000*W ∧ ‖perp v E.q‖ ≤ 9000*W := by
  have ht := weight j k b g.next l r t
  have hw := j.pos.le.trans l
  have big := g.positive x
  have step : d ≤ 4*(A.r*(ε*read A.n w)) :=
    x.reach.trans (by linarith only [mul_le_mul_of_nonneg_left g.order A.pos.le])
  have bound : -(ε*A.shift E.q) ≤ A.r*(ε*read A.n w)/100+100*W := by
    linarith only [q,step,x.pos]
  obtain ⟨z,z'⟩ := power A w E.onLine hw a m g.next x.sign big.le g.second bound
    (j.dist.trans l) ht o
  have y := g.first.trans (by linarith only [g.order] :
    4*(ε*read A.n v) ≤ 4*(ε*read A.n w))
  exact ⟨by linarith only [step,z],
    (transfer A v E.onLine hw a m g.near y (x.chord.trans step) z z').2⟩

end
end Voronoi.Lever
