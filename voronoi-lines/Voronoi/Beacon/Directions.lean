import Voronoi.Beacon.Shadow

/-!
# A large direction gap forces a large reading
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem sign (x : ℝ) : ∃ ε : ℝ, |ε| = 1 ∧ 0 ≤ ε*x := by
  rcases le_total 0 x with h|h
  · exact ⟨1,by norm_num,by simpa only [one_mul] using h⟩
  exact ⟨-1,by norm_num,by simpa only [neg_one_mul,neg_nonneg] using h⟩

namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem power (k : ¬ Tight u v d h) : 10^15*rate X v ≤ gap u v * turn X A := by
  have t : h ≤ 10^6 * d * gap u v := le_of_not_ge k
  apply le_of_mul_le_mul_left _ (mul_pos X.pos p.pd)
  have z := mul_le_mul_of_nonneg_left t (mul_pos X.pos p.positive).le
  have w := mul_le_mul_of_nonneg_left p.len p.pd.le
  rw [← rate_mul] at w
  linarith only [z,p.far,w,sq_nonneg d]

theorem reading (k : ¬ Tight u v d h) :
    gap u v * turn X A ≤ 8*|read A.n v| := by
  obtain ⟨ε,z,w⟩ := sign (coord f (v.u-u.u))
  obtain ⟨γ,y,t⟩ := sign (coord f A.n - coord f X.n)
  have g : 4 * gap u v ≤ 1 := by linarith only [p.slim]
  have h₀ : 0 ≤ rate X v := (abs_nonneg _).trans (abs_le_rate X v)
  have a := narrow p.start p.finish g z w y t (by linarith only [h₀,p.power k])
  exact (le_max_right ..).trans (a.trans (mul_le_mul_of_nonneg_left
    (signed_le (by rw [abs_mul,y,z,one_mul]) _) (by norm_num)))

theorem line (k : ¬ Tight u v d h) :
    turn X A*h ≤ 10^7*d*|read A.n v| := by
  have t : h ≤ 10^6 * d * gap u v := le_of_not_ge k
  linarith only [mul_le_mul_of_nonneg_left t p.positive.le,
    mul_le_mul_of_nonneg_left (p.reading k) p.pd.le,
    mul_nonneg p.pd.le (abs_nonneg (read A.n v))]

end Shadow

end
end Voronoi.Beacon
