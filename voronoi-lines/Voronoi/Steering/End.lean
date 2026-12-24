import Voronoi.Steering.Strong

/-!
# Local tests for the two families of strong ends
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem Stable.test (s : Stable X v α) (c : Scale X v G (slope X v α))
    (x : Cap f X) (a : Cap f A) (obs : A.Safe v) (z : |ε| = 1)
    (p : rate X v ≤ 2*(ε*read X.n v))
    (l : α ≤ 3 * turn X A) (r : turn X A ≤ 2*α)
    (turns : 0 ≤ γ*(coord f A.n - coord f X.n)) :
    Applies X v (length X v G (slope X v α)) ε (Strong f X v G (slope X v α) γ)
      A.q (A.r * (2*α)) :=
  c.local_apply x a z obs (s.directed r z p) (s.reach_le A) turns (s.big l)

theorem middle (s : Scale X v G (gap u v))
    (x : Cap f X) (a : Cap f A) (obs : A.Safe v)
    (w : Window f X.n t b) (y : Window f A.n h B)
    (l : t ≤ h) (m : 0 ≤ b) (q : 0 ≤ B)
    (z : |ε| = 1) (p : rate X v ≤ 2*(ε*read X.n v))
    (j : Chosen f X v ε) (k : 10^8 * gap u v * b ≤ rate X v)
    (turns : coord f X.n ≤ coord f A.n)
    (big : rate X v ≤ 6 * gap u v * turn X A) :
    Applies X v (length X v G (gap u v)) ε (Strong f X v G (gap u v) 1) A.q (A.r * B/2) := by
  have sm : 4 * gap u v ≤ 1 := by linarith only [s.small,s.positive]
  have ix : 10^6 * gap u v * b ≤ rate X v := by
    linarith only [k,mul_nonneg s.positive.le m]
  exact s.local_apply x a z obs (scalar x a w y l q sm z p j k)
    (present s.positive w y l ix) (by rw [one_mul]; exact sub_nonneg.mpr turns) big

end
end Voronoi.Steering
