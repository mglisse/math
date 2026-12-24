import Voronoi.Beacon.Forward

/-!
# Two large turns are impossible at nearby stations on one pair
-/

namespace Voronoi.Beacon

open Exponent Watch Propagation Steering
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


namespace Shadow
variable (p : Shadow f X A v d h)
include p

theorem equal (q : Shadow f A X v D B) (k : Tight u v d h) (l : Tight u v D B)
    (w : ‖A.q-X.q‖ ≤ 10*d) : False := by
  have g : B ≤ 50*h := by linarith only [q.toRay.lower l,p.narrow_width k w]
  have z := q.own
  rw [reverse A X] at z
  linarith only [z,p.full k w,p.upper,mul_le_mul_of_nonneg_left g p.positive.le]

theorem remote (q : Shadow f A X v D B) (y : Tight u v d h ↔ Tight u v D B)
    (w : ‖A.q-X.q‖ ≤ 10*max d D) : False := by
  by_cases k : Tight u v d h
  · rcases max_choice d D with u|u
    · exact p.equal q k (y.mp k) (u ▸ w)
    exact q.equal p (y.mp k) k (by rw [norm_sub_rev]; exact u ▸ w)
  exact p.distinct q k (mt y.mpr k)

end Shadow

end
end Voronoi.Beacon
