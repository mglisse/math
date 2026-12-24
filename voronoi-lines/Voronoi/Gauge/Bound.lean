import Voronoi.Gauge.Station

/-!
# Two complementary bounds on a repeated pair of contacts
-/

namespace Voronoi.Gauge

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Watch Steering
variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

theorem width (x : Cap f X) (a : Cap f A)
    (s : Scale X v G K) (y : A.Tied v) :
    turn X A*‖perp v X.q‖ ≤ 10*(X.len v*rate X v+(A.len v+dist X.q A.q)*rate A v) := by
  have k : gap u v ≤ 1 := by linarith only [s.covers,s.small,s.positive]
  exact (span x a s.off).trans (mul_le_mul_of_nonneg_left
    (add_le_add (support s.tie) (local_read X y k)) (by norm_num))

theorem move (s : Scale X v G K) (y : A.Tied v)
    (g : rate A v ≤ 2*|read A.n v|) :
    dist X.q A.q*rate A v ≤ 4*(X.len v*rate X v + turn X A*G + A.len v*rate A v) := by
  have k : gap u v ≤ 1 := by linarith only [s.covers,s.small,s.positive]
  exact (station s.tie y k g).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left s.width
      (show 0 ≤ turn X A from norm_nonneg _))) le_rfl) (by norm_num))

end
end Voronoi.Gauge
