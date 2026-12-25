import Voronoi.LocalPlanes.Crossing

/-!
# All observers use the same translated contacts
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

def Signed (S : Sample R3 (some d)) (N : R3)
    (L H : α × α → Fin b → ℝ) (c : ℝ) :=
  ∀ (z : α × α) (i : S.label) (W : Finset S.label) (t : Fin b),
    inner ℝ (S.Q W i) N ∈ Ioo (L z t) (H z t) →
    Within (ParallelPlanes.sign S N i) (adjusted c (L z t)) (adjusted c (H z t))
      ((frame S N c).L i) ((frame S N c).X W)

theorem translate [Fintype α] (v : ‖N‖ = 1) (g : Active S N) :
    ∃ c : ℝ, 0 < c ∧ Signed S N L H c := by
  apply Eventually.exists (f:=atTop)
  refine (eventually_gt_atTop (0:ℝ)).and ?_
  unfold Signed
  refine eventually_all.mpr fun z => eventually_all.mpr fun i =>
    eventually_all.mpr fun W => eventually_all.mpr fun t => ?_
  by_cases h : inner ℝ (S.Q W i) N ∈ Ioo (L z t) (H z t)
  · exact (within v g h).mono fun _ m _ => m
  exact Eventually.of_forall fun _ u => (h u).elim

theorem Planes.track (v : ‖N‖ = 1) (g : Active S N) (p : Planes S E N L H B k c)
    (h : inner ℝ (S.Q W i) N ∈ Ioo (L z t) (H z t)) :
    Track N (fun t => B t z) ((frame S N c).L i) t ((frame S N c).X W) := by
  apply ParallelPlanes.track (L:=fun i => L z i + c) (H:=fun i => H z i + c)
    (active g c) (p.lower z) (p.upper z)
  rw [height v]
  exact ⟨add_lt_add_left h.1 _,add_lt_add_left h.2 _⟩

end
end Voronoi.LocalPlanes
