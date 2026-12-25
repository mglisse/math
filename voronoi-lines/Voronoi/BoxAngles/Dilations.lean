import Voronoi.OpposedRows.Pole

/-!
# Reading a ray using a scaled center
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

theorem scale_height (N X : R3) (r : ℝ) :
    z N (r • X) = r*z N X := by
  rw [alt,alt,real_inner_smul_right]

theorem scale_width (N X : R3) (a : 0 < r) :
    ‖h N (r • X)‖ = r*‖h N X‖ := by
  rw [map_smul,norm_smul,Real.norm_of_nonneg a.le]

theorem scale_slope (N X : R3) (a : 0 < r) :
    Polar.slope N (r • X) = Polar.slope N X := by
  rw [Polar.slope,Polar.slope,scale_height,scale_width N X a,mul_div_mul_left _ _ a.ne']

theorem scale_ray (N X : R3) (a : 0 < r) :
    Polar.ray N (r • X) = Polar.ray N X := by
  unfold Polar.ray Frame.direction
  rw [scale_width N X a,map_smul,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ a.ne']

end
end Voronoi.BoxAngles
