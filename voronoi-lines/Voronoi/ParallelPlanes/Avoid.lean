import Voronoi.ParallelPlanes.Levels

/-!
# Choosing the planes in the gaps after the slabs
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

theorem avoid (act : Active S N) (sep : ∀ ⦃i j⦄, i < j → H i < L j) :
    ∃ B : Fin b → ℝ, (∀ t, H t < B t) ∧ (∀ ⦃i j⦄, i < j → B i < L j) ∧
      ∀ t, Apart S N (B t) := by
  have one (i : Fin b) : ∃ z, H i < z ∧ (∀ j, i < j → z < L j) ∧ Apart S N z := by
    have e : ∀ᶠ z in 𝓝[>] H i, ∀ j, i < j → z < L j := by
      refine eventually_all.mpr fun j => ?_
      by_cases v : i < j
      · filter_upwards [Ioo_mem_nhdsGT (sep v)] with z h _
        exact h.2
      exact Eventually.of_forall fun _ g => (v g).elim
    have f : ∀ᶠ z in 𝓝[>] H i, H i < z := self_mem_nhdsWithin
    exact (f.and (e.and (away act _))).exists
  choose B h u v using one
  exact ⟨B,h,fun _ _ l => u _ _ l,v⟩

theorem track (act : Active S N) (p : ∀ t, H t < B t)
    (g : ∀ ⦃i j⦄, i < j → B i < L j)
    (a : inner ℝ (S.Q W i) N ∈ Ioo (L t) (H t)) :
    Track N B (S.L i) t (S.X W) :=
  ⟨act i,a.2.trans (p t),fun _ h => (g h).trans a.1⟩

end
end Voronoi.ParallelPlanes
