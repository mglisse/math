import Voronoi.Steering.Push

/-!
# Moving between the two descriptions of a short chord
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}


theorem own_tied (X : Sphere u) : X.Tied u := by
  rw [Sphere.Tied,Site.residual,X.own,Sphere.center,add_sub_cancel_left,
    norm_smul,X.unit,mul_one,Real.norm_eq_abs,abs_of_pos X.pos]

theorem gap_comm (u v : Site R3) : gap u v = gap v u := norm_sub_rev .. 

structure Pair (X : Sphere u) (Y : Sphere v) (G : ℝ) : Prop where
  center : X.center = Y.center
  radius : X.r = Y.r
  width : G = max ‖perp v X.q‖ ‖perp u Y.q‖

namespace Pair
variable (p : Pair X Y G)
include p

theorem swap : Pair Y X G :=
  ⟨p.center.symm,p.radius.symm,p.width.trans (max_comm ..)⟩

theorem tie : X.Tied v := by rw [Sphere.Tied,p.center,p.radius]; exact own_tied Y

theorem chord : X.len v = ‖Y.q-X.q‖ := by rw [Sphere.len,p.center,Y.own]

theorem equal : X.len v = Y.len u := by rw [p.chord,p.swap.chord,norm_sub_rev]

theorem ratio : rate X v = rate Y u := by rw [rate,rate,p.equal,p.radius]

theorem same (K : ℝ) : length X v G K = length Y u G K := by
  rw [length,length,p.equal]

theorem scale (s : Scale X v G K) : Scale Y u G K :=
  ⟨p.swap.tie,p.equal ▸ s.chord,p.width.symm ▸ le_max_right ..,s.positive,
    (gap_comm ..).trans_le s.covers,s.small⟩

theorem almost : G ≤ ‖perp v X.q‖ + 2 * X.len v * gap u v := by
  rw [p.width]
  have z := norm_sub_le (perp v X.q + perp u Y.q) (perp v X.q)
  rw [add_sub_cancel_left] at z
  have r : 0 ≤ X.len v := norm_nonneg _
  have g : 0 ≤ gap u v := norm_nonneg _
  exact max_le (le_add_of_nonneg_right (by positivity)) (by
    unfold gap
    linarith only [X.reverse_offset Y p.center,z])

end Pair

end
end Voronoi.Steering
