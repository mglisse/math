import Voronoi.ParallelPlanes.Translate

/-!
# The squared norm reads the slab coordinate after a large translation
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

def adjusted (z a : ℝ) := z^2 + 2*z*a

theorem adjusts (g : 0 < z) : StrictMono (adjusted z) := by
  intro l u h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (by positivity)) _

theorem norm_sq (v : ‖N‖ = 1) (X : R3) (z : ℝ) :
    ‖X + z • N‖^2 = adjusted z (inner ℝ X N) + ‖X‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,v,mul_one,Real.norm_eq_abs,sq_abs]
  unfold adjusted
  ring

theorem open_range (v : ‖N‖ = 1) (a : inner ℝ X N ∈ Ioo l u) :
    ∀ᶠ z : ℝ in atTop, ‖X + z • N‖^2 ∈ Ioo (adjusted z l) (adjusted z u) := by
  have p := sub_pos.mpr a.2
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (‖X‖^2/(u-inner ℝ X N))] with z h r
  rw [norm_sq v]
  refine ⟨(adjusts h a.1).trans_le (le_add_of_nonneg_right (sq_nonneg _)),?_⟩
  unfold adjusted
  linarith only [(div_lt_iff₀ p).mp r,mul_pos h p]

theorem powers (v : ‖N‖ = 1) (a : inner ℝ (S.Q W i) N ∈ Ioo l u) :
    ∀ᶠ z : ℝ in atTop, ‖(frame S N z).Q W i‖^2 ∈ Ioo (adjusted z l) (adjusted z u) := by
  simp only [shift]
  exact open_range v a

end
end Voronoi.ParallelPlanes
