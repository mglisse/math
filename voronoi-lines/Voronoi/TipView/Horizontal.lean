import Voronoi.PinnedRows.Poles
import Voronoi.MixedLists.Sparse
import Voronoi.Exponent.GenericAxis

/-!
# Comparing a projected center with the difference of two normals
-/

namespace Voronoi.TipView

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X X₀ N₀ : R3}

open Height

theorem height (u : ‖N‖ = 1) (v : ‖U‖ = 1) :
    ‖Height.h N U-(U-N)‖ = ‖U-N‖^2/2 := by
  have t : 1 - z N U = ‖U-N‖^2/2 := by
    rw [alt,norm_sub_sq_real,u,v,real_inner_comm U N]
    ring
  rw [horizontal,show U-z N U • N-(U-N) = (1-z N U) • N by
    rw [sub_smul,one_smul]; abel,t,norm_smul,Real.norm_eq_abs,u,mul_one,
    abs_of_nonneg (by positivity)]

theorem horizontal_error (u : ‖N‖ = 1) (v : ‖U‖ = 1) (pr : 0 < R)
    (center : X = P + R • U) :
    ‖Height.h N X-R • (U-N₀)‖ ≤ ‖P‖ + R*(‖U-N‖^2/2+‖N₀-N‖) := by
  rw [center,map_add,map_smul,add_sub_assoc,← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add (h_bound u P) ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pr]
  apply mul_le_mul_of_nonneg_left _ pr.le
  have t := norm_sub_le_norm_sub_add_norm_sub (Height.h N U) (U-N) (U-N₀)
  rw [height u v,sub_sub_sub_cancel_left] at t
  exact t

end
end Voronoi.TipView
