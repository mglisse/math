import Voronoi.ParallelPlanes.Powers

/-!
# The sign of a station eventually depends only on the line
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

def sign (S : Sample R3 (some d)) (N : R3) (i : S.label) :=
  decide (0 < inner ℝ (S.L i).u N)

theorem signed (h : p ≠ 0) (a : ℝ) :
    ∀ᶠ z : ℝ in atTop, side (decide (0 < p)) (a+z*p) ∧ a+z*p ≠ 0 := by
  rcases h.lt_or_gt with b|b
  · filter_upwards [eventually_gt_atTop (a/(-p))] with z u
    have e : a+z*p < 0 := by linarith only [(div_lt_iff₀ (neg_pos.mpr b)).mp u]
    exact ⟨by simpa only [side,decide_eq_true_eq,if_neg (not_lt.mpr b.le)] using e.le,e.ne⟩
  filter_upwards [eventually_gt_atTop (-a/p)] with z u
  have e : 0 < a+z*p := by linarith only [(div_lt_iff₀ b).mp u]
  exact ⟨by simpa only [side,decide_eq_true_eq,if_pos b] using e.le,e.ne'⟩

theorem within (v : ‖N‖ = 1) (g : Active S N)
    (a : inner ℝ (S.Q W i) N ∈ Ioo l u) :
    ∀ᶠ z : ℝ in atTop, Within (sign S N i) (adjusted z l) (adjusted z u)
      ((frame S N z).L i) ((frame S N z).X W) := by
  filter_upwards [signed (g i) ((S.L i).station (S.X W)),powers v a] with z b e
  unfold Within
  rw [station]
  exact ⟨b.1,b.2,e⟩

end
end Voronoi.ParallelPlanes
