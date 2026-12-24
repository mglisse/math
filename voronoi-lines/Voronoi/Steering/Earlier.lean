import Voronoi.Steering.Increase

/-!
# Small turns and the choice of direction on the arc
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem quiet (a : |ε| = 1) (p : rate X v ≤ 2*(ε*read X.n v))
    (l : 4 * (gap u v * turn X A) ≤ rate X v)
    (k : K * turn X A ≤ 2*rate X v) :
    Directed X A v K ε := by
  have g : |-ε| = 1 := by rw [abs_neg,a]
  have z := (signed_le g _).trans (delta X A v)
  have n : 0 ≤ rate X v := (abs_nonneg _).trans (abs_le_rate X v)
  unfold Directed value
  exact max_le (by linarith only [p,l,k,z,n]) (by linarith only [p,l,k,z,n])

theorem small_arc (x : Cap f X) (a : Cap f A) : turn X A ≤ 1/100 := by
  unfold turn
  linarith only [norm_sub_le_norm_sub_add_norm_sub A.n f.T X.n,norm_sub_rev f.T X.n,x.2,a.2]

/-- The selected direction of the normal coordinate need only be
specified for the small normalized readings. -/
def Chosen (f : Frame R3) (X : Sphere u) (v : Site R3) (ε : ℝ) :=
  4 * rate X v ≤ gap u v → 0 ≤ ε * coord f (v.u-u.u)

theorem forward (x : Cap f X) (a : Cap f A) (small : 4 * gap u v ≤ 1)
    (z : |ε| = 1) (p : rate X v ≤ 2*(ε*read X.n v)) (t : Chosen f X v ε)
    (back : coord f A.n < coord f X.n → 4 * gap u v * turn X A ≤ rate X v) :
    Directed X A v (gap u v) ε := by
  by_cases q : 4 * (gap u v * turn X A) ≤ rate X v
  · have n : 0 ≤ rate X v := (abs_nonneg _).trans (abs_le_rate X v)
    exact quiet z p q (by linarith only [n,q])
  have l : coord f X.n ≤ coord f A.n := by
    by_contra! h
    linarith only [back h,not_le.mp q]
  have r : 4 * rate X v ≤ gap u v := by
    have j := mul_le_mul_of_nonneg_left (small_arc x a) (show 0 ≤ gap u v from norm_nonneg _)
    linarith only [j,not_le.mp q,show 0 ≤ gap u v from norm_nonneg _]
  exact increasing x a l (tangent x small r z (t r)) p

end
end Voronoi.Steering
