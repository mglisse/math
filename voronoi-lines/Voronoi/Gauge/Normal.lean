import Voronoi.Steering.End

/-!
# A vector in the normal plane from two readings
-/

namespace Voronoi.Gauge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem span (x : Cap f X) (a : Cap f A) (orth : 8*|inner ℝ u.u P| ≤ ‖P‖) :
    turn X A*‖P‖ ≤ 10*(|inner ℝ X.n P| + |inner ℝ A.n P|) := by
  by_cases h : 4*|inner ℝ X.n P| ≤ ‖P‖
  · have g := mul_le_mul (along x a).signed (Steering.span x h orth)
      (by positivity) (by positivity)
    have p := (along x a).product P
    have d := abs_sub (inner ℝ (A.n-X.n) P)
      (inner ℝ (A.n-X.n) P-inner ℝ (A.n-X.n) f.e * inner ℝ P f.e)
    rw [sub_sub_cancel,abs_mul] at d
    have b := abs_sub (inner ℝ A.n P) (inner ℝ X.n P)
    rw [←inner_sub_left] at b
    unfold turn
    rw [coord] at g
    linarith only [g,p,d,b,abs_nonneg (inner ℝ (A.n-X.n) P),
      mul_nonneg (norm_nonneg (A.n-X.n)) (norm_nonneg P)]
  have l : turn X A ≤ 2 := by
    have y := norm_sub_le A.n X.n
    rw [A.unit,X.unit] at y
    exact y.trans (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right l (norm_nonneg P),not_le.mp h,
    norm_nonneg P,abs_nonneg (inner ℝ A.n P)]

end
end Voronoi.Gauge
