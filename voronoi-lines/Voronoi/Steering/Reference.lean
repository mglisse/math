import Voronoi.Propagation.Bound

/-!
# One choice of station scale for three regimes
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

def gap (u v : Site R3) := ‖u.u-v.u‖
def turn (X A : Sphere u) := ‖A.n-X.n‖
def rate (X : Sphere u) (v : Site R3) := X.len v / X.r
def value (X A : Sphere u) (v : Site R3) (K : ℝ) :=
  max (rate X v) (K * turn X A)
def length (X : Sphere u) (v : Site R3) (G K : ℝ) := X.len v + G/K

theorem rate_mul (X : Sphere u) (v : Site R3) :
    X.r * rate X v = X.len v := mul_div_cancel₀ _ X.pos.ne'

theorem abs_le_rate (X : Sphere u) (v : Site R3) : |read X.n v| ≤ rate X v := by
  rw [rate,le_div_iff₀ X.pos,mul_comm]
  exact X.read_le v

theorem delta (X A : Sphere u) (v : Site R3) :
    |read A.n v-read X.n v| ≤ turn X A * gap u v := A.change v X

/-- K is the direction gap, or a larger slope when the reading
is stable. G can be taken from either short end if it bounds both
perpendicular lengths. -/
structure Scale (X : Sphere u) (v : Site R3) (G K : ℝ) : Prop where
  tie : X.Tied v
  chord : 0 < X.len v
  width : ‖perp v X.q‖ ≤ G
  positive : 0 < K
  covers : gap u v ≤ K
  small : 10^16*K ≤ 1

namespace Scale
variable (s : Scale X v G K)
include s

theorem p : 0 < rate X v := div_pos s.chord X.pos

theorem nonneg : 0 ≤ G := (norm_nonneg _).trans s.width

theorem bigger : X.len v ≤ length X v G K := le_add_of_nonneg_right
  (div_nonneg s.nonneg s.positive.le)

theorem pos : 0 < length X v G K := s.chord.trans_le s.bigger

theorem room : G ≤ length X v G K * K := by
  rw [length,add_mul,div_mul_cancel₀ _ s.positive.ne']
  exact le_add_of_nonneg_left (mul_nonneg s.chord.le s.positive.le)

theorem tiny : 10^16 * G ≤ length X v G K := by
  linarith only [s.room,mul_le_mul_of_nonneg_left s.small s.pos.le]

end Scale

end
end Voronoi.Steering
