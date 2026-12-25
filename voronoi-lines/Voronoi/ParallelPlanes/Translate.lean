import Voronoi.RowPlanes.Either
import Voronoi.MonotoneSlice.Vertical

/-!
# Translation in the direction normal to the slabs
-/

namespace Voronoi.ParallelPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall RowPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {l u p z a c : ℝ} {L H B : Fin b → ℝ} {t : Fin b}
open scoped Topology

def frame (S : Sample R3 (some d)) (N : R3) (z : ℝ) :=
  S.inUnits (-(z • N)) one_pos

theorem shift (S : Sample R3 (some d)) (N : R3) (z : ℝ) (W : Finset S.label)
    (i : S.label) : (frame S N z).Q W i = S.Q W i + z • N := by
  change ((S.L i).inUnits _ 1).foot (Site.moved _ 1 (S.X W)) = _
  rw [Site.inUnits_foot,Site.moved,inv_one,one_smul,sub_neg_eq_add]
  rfl

theorem height (v : ‖N‖ = 1) :
    inner ℝ ((frame S N z).Q W i) N = inner ℝ (S.Q W i) N + z := by
  rw [shift,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,v,one_pow,mul_one]

theorem station (S : Sample R3 (some d)) (N : R3) (z : ℝ) (W : Finset S.label)
    (i : S.label) :
    ((frame S N z).L i).station ((frame S N z).X W) =
      (S.L i).station (S.X W) + z*inner ℝ (S.L i).u N := by
  change inner ℝ (S.L i).u (Site.moved (-(z • N)) 1 (S.X W)) = _
  rw [Site.moved,inv_one,one_smul,sub_neg_eq_add,inner_add_right,real_inner_smul_right]
  rfl

theorem active (v : Active S N) (z : ℝ) : Active (frame S N z) N := v

end
end Voronoi.ParallelPlanes
