import Voronoi.Steering.Caps

/-!
# Estimating the projection and its sign
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem signed_le (z : |ε| = 1) (x : ℝ) : ε*x ≤ |x| := by
  simpa only [abs_mul,z,one_mul] using le_abs_self (ε*x)

theorem projection (x : Cap f X) (a : Cap f A)
    (z : |γ| = 1) (h : 0 ≤ γ*(coord f A.n - coord f X.n))
    (p : Faces f P ε) :
    2 * turn X A * ‖P‖ ≤ 5 * ((γ*ε) * inner ℝ (A.n-X.n) P) := by
  have g : 0 ≤ γ*coord f (A.n-X.n) :=
    by rw [coord,inner_sub_left]; exact h
  have t := mul_le_mul (face x a z h) p.2 (norm_nonneg _) (by positivity)
  have w := (along x a).product P
  change 100*|inner ℝ (A.n-X.n) P - coord f (A.n-X.n) * coord f P| ≤ turn X A*‖P‖ at w
  have k : |-(γ*ε)| = 1 := by rw [abs_neg,abs_mul,z,p.1,one_mul]
  have q := signed_le k (inner ℝ (A.n-X.n) P - coord f (A.n-X.n) * coord f P)
  linarith only [t,w,q,mul_nonneg (show 0 ≤ turn X A from norm_nonneg _) (norm_nonneg P)]

theorem towards (x : Cap f X) (a : Cap f A)
    (h : coord f X.n ≤ coord f A.n) (p : Faces f P ε) :
    2 * turn X A * ‖P‖ ≤ 5 * (ε * inner ℝ (A.n-X.n) P) := by
  simpa only [one_mul] using projection x a (show |(1:ℝ)| = 1 by norm_num)
    (by rw [one_mul]; exact sub_nonneg.mpr h) p

end
end Voronoi.Steering
