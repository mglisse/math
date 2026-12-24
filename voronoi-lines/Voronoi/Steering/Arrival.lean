import Voronoi.Steering.Allowance

/-!
# A single lower bound supplies applicability on any path
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

def Directed (X A : Sphere u) (v : Site R3) (K ε : ℝ) :=
  value X A v K ≤ 8*(ε*read A.n v)

def reach (X A : Sphere u) (v : Site R3) (K : ℝ) :=
  A.r * (value X A v K / K)

theorem travel (X A : Sphere u) (v : Site R3) (m : 0 < K) :
    A.r * turn X A ≤ reach X A v K := by
  apply mul_le_mul_of_nonneg_left _ A.pos.le
  rw [le_div_iff₀ m,mul_comm]
  exact le_max_right ..

theorem horizon (X A : Sphere u) (v : Site R3) (m : 0 < K) :
    A.r * (rate X v / K) ≤ reach X A v K :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left ..) m.le) A.pos.le

namespace Scale
variable (s : Scale X v G K)
include s

theorem apply_test (a : |ε| = 1) (obs : A.Safe v) (h : Directed X A v K ε)
    (room : b ≤ reach X A v K) {hard : Prop}
    (extra : hard → Push X A v (length X v G K) (value X A v K)) :
    Applies X v (length X v G K) ε hard A.q b := by
  have v₀ : rate X v ≤ value X A v K := le_max_left ..
  refine ⟨A,_,_,rfl,?_,s.input v₀,⟨obs,a,h,?_⟩,extra⟩
  · have l := mul_pos A.pos (div_pos (s.large A) s.positive)
    unfold reach at room
    linarith only [room,l]
  rw [le_div_iff₀ s.positive,mul_comm]
  exact le_max_right ..

theorem ordinary (a : |ε| = 1) (obs : A.Safe v) (h : Directed X A v K ε)
    (room : b ≤ reach X A v K) :
    Applies X v (length X v G K) ε False A.q b :=
  s.apply_test a obs h room False.elim

end Scale

end
end Voronoi.Steering
