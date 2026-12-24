import Voronoi.Lever.Energy

/-!
# Two simultaneous bounds from a losing line
-/

namespace Voronoi.Lever

open Exponent Exponent.Count Nearest ContactOrder Watch Bearing
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X Y Z N T P O : R3}
variable {r s b U W B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ}
variable {A E F : Sphere u}

theorem solve (a : 0 < α) (w : 0 ≤ W) (p : 0 < r)
    (k : 0 ≤ K) (j : K ≤ W) (y : 1/2 ≤ t) (z : t ≤ 1) (h : |ε| = 1)
    (x : 0 ≤ ε*b) (m : 400*|s| ≤ r*α) (l : 0 ≤ L) (u : L ≤ 1) (d : α*L ≤ 4*(ε*b))
    (q : -(ε*s) ≤ r*(ε*b)/100+100*W) (g : |D| ≤ 20*W*(ε*b))
    (e : (r*b)^2+2*s*t*(r*b) ≤ (K+|s| *L)^2-2*r*D) :
    r*(ε*b) ≤ 2000*W ∧ |s| *(r*(ε*b)) ≤ 10^7*W^2 := by
  have v := mul_nonneg p.le x
  have c := shift a m l u d
  have j' := pow_le_pow_left₀ (add_nonneg k (mul_nonneg (abs_nonneg s) l))
    (add_le_add_left j (|s| *L)) 2
  have b₀ : |ε*s| = |s| := by rw [abs_mul,h,one_mul]
  have ν : (r*(ε*b))^2 = (r*b)^2 := by rw [mul_pow,mul_pow,signed_sq h,one_mul,mul_pow]
  have μ : 2*(ε*s)*t*(r*(ε*b)) = 2*s*t*(r*b) := by
    calc
      _ = 2*t*r*(ε*s*(ε*b)) := by ring
      _ = _ := by rw [mixed h]; ring
  have cost := energy (s:=ε*s) w v y z q (show (|s| *L)^2 ≤ |ε*s| *(r*(ε*b))/100 by
    rw [b₀]; exact c) (by
      rw [ν,μ]
      linarith only [e,j',mul_le_mul_of_nonneg_left (abs_le.mp g).1 p.le])
  rw [b₀] at cost
  exact limit w v cost

end
end Voronoi.Lever
