import Voronoi.Steering.Earlier

/-!
# Reading a lower endpoint in the scalar order
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

/-- The order uses an endpoint slightly before the observed normal. -/
def Window (f : Frame R3) (N : R3) (t b : ℝ) :=
  b ≤ coord f N-t ∧ coord f N-t ≤ 10^6*b

theorem window (x : Window f X.n t b) (y : Window f A.n h B)
    (l : t ≤ h) :
    B ≤ turn X A + 10^6*b := by
  have g : coord f A.n - coord f X.n ≤ turn X A :=
    (le_abs_self _).trans (step_le ..)
  linarith only [x.2,y.1,l,g]

theorem back (x : Cap f X) (a : Cap f A)
    (w : Window f X.n t b) (y : Window f A.n h B) (p : 0 ≤ B)
    (l : t ≤ h) (e : coord f A.n < coord f X.n) :
    turn X A ≤ 2*10^6*b := by
  have z := measure x a
  rw [abs_of_neg (sub_neg.mpr e)] at z
  linarith only [w.2,y.1,p,l,z,sub_neg.mpr e]

theorem present (k : 0 < K) (w : Window f X.n t b) (y : Window f A.n h B)
    (l : t ≤ h) (m : 10^6 * K * b ≤ rate X v) :
    A.r * B/2 ≤ reach X A v K := by
  have r : 10^6 * b ≤ rate X v/K := by
    rw [le_div_iff₀ k]
    linarith only [m]
  linarith only [mul_le_mul_of_nonneg_left (window w y l) A.pos.le,
    mul_le_mul_of_nonneg_left r A.pos.le,travel X A v k,horizon X A v k]

theorem later (w : Window f X.n t b) (y : Window f A.n h B)
    (l : t + 2*10^6*b ≤ h) (p : 0 ≤ b) (q : 0 ≤ B) :
    coord f X.n ≤ coord f A.n ∧ 10^6*b+B ≤ turn X A := by
  have g : coord f A.n - coord f X.n ≤ turn X A :=
    (le_abs_self _).trans (step_le ..)
  constructor <;> linarith only [w.2,y.1,l,p,q,g]

theorem scalar (x : Cap f X) (a : Cap f A)
    (w : Window f X.n t b) (y : Window f A.n h B) (l : t ≤ h) (q : 0 ≤ B)
    (s : 4 * gap u v ≤ 1) (z : |ε| = 1) (p : rate X v ≤ 2*(ε*read X.n v))
    (t : Chosen f X v ε) (m : 10^8 * gap u v * b ≤ rate X v) :
    Directed X A v (gap u v) ε := by
  apply forward x a s z p t
  intro g
  have r := mul_le_mul_of_nonneg_left (back x a w y q l g)
    (show 0 ≤ gap u v from norm_nonneg _)
  have t := (abs_nonneg _).trans (abs_le_rate X v)
  linarith only [m,r,t]

end
end Voronoi.Steering
