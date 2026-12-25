import Voronoi.ParallelPlanes.Slabs

/-!
# All but finitely many levels distinguish the input lines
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

def Apart (S : Sample R3 (some d)) (N : R3) (z : ℝ) :=
  ∀ i j, i ≠ j → place (S.L i) N z ≠ place (S.L j) N z

theorem away (act : Active S N) (l : ℝ) :
    ∀ᶠ H in 𝓝[>] l, Apart S N H := by
  unfold Apart
  simp only [eventually_all]
  intro i j ne
  by_cases w : place (S.L i) N l = place (S.L j) N l
  · filter_upwards [self_mem_nhdsWithin] with t h e
    exact (show l < t from h).ne (Flow.unique act ne w e)
  have c (i) : Continuous (place (S.L i) N) := by
    unfold place Site.atStation
    fun_prop
  exact (((c i).continuousAt.sub (c j).continuousAt).eventually_ne (sub_ne_zero.mpr w) |>.mono
    fun _ h => sub_ne_zero.mp h).filter_mono nhdsWithin_le_nhds

end
end Voronoi.ParallelPlanes
