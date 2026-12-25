import Voronoi.ParallelPlanes.Crossing
import Voronoi.MonotoneSlice.Bounds

/-!
# A bound for contact projections in ordered open slabs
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

open Budget

theorem read (unit : ‖N‖ = 1) (g : Active S N)
    (paths : Paths n) (cap : 2^levels S.n ≤ Towers.tower J)
    (many : StraightSlice.horizontal d n J ≤ b)
    (sep : ∀ ⦃i j⦄, i < j → H i < L j) (a : Across S F N L H) :
    Sparse univ F q (fee d n J b) := by
  obtain ⟨z,p,v⟩ := ((eventually_gt_atTop (0:ℝ)).and (slabs unit g a)).exists
  exact crossing (S:=frame S N z) unit (active g _) paths (levels_large S.n).le cap many
    (fun _ _ h => add_lt_add_left (sep h) z) (fun _ _ h => adjusts p (sep h)) v

theorem exposed (paths : Paths n) (cap : 2^levels S.n ≤ Towers.tower J)
    (many : StraightSlice.horizontal d n J ≤ b) (p : Planes S F b) :
    Sparse univ F q (fee d n J b) := by
  obtain ⟨A,u,v⟩ := p
  obtain ⟨N,l,r,g⟩ := all_active S A u
  obtain ⟨L,H,sep,a⟩ := v N l r
  exact read l g paths cap many sep a

end
end Voronoi.ParallelPlanes
