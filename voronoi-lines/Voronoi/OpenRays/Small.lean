import Voronoi.OpenRays.Pick

/-!
# A common drawing on the selected test
-/

namespace Voronoi.OpenRays

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps TiltedLevel CenterSlice
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}
variable {r s : Fin (S.k+2)}

open OpposedRows

variable {R : TestGraph S 0} {z₀ : R.edge → Z}
variable {T : Table S Z (b+1)} {w : Fin (b+1) → Z → Bool → ℝ}

theorem rows (p : Seen T V E L) (v : Ready T V E f w)
    (h : Small V E) (c : OpposedRows.Represents T E R z₀) :
    ∃ O : R3, BeamRows.Observed R f O
      (fun (i : Fin b) e => T.X i.succ (z₀ e)) := by
  obtain ⟨x,m⟩ := h.used
  refine ⟨contact T 0 x false,⟨?_,?_,?_⟩,fun i e => c.hit p i.succ e⟩
  · intro i e
    rw [c.left]
    exact (v (h.near x m _ (c.mem e)) (Fin.succ_pos i)).1
  · intro i e
    rw [c.right]
    exact (v (h.near x m _ (c.mem e)) (Fin.succ_pos i)).2.1
  intro i j ij e z
  rw [c.left,c.right,c.left j.succ z,c.right j.succ z]
  have early := (v (h.near x m _ (c.mem e)) (Fin.succ_pos i)).2.2.1
  have later := (v (h.near x m _ (c.mem z)) (Fin.succ_pos j)).2.2.2.1
  have gap := (v (h.near _ (c.mem e) _ (c.mem z)) (Fin.succ_lt_succ_iff.mpr ij)).2.2.2.2
  have u : 0 ≤ chordSize T i.succ (z₀ e) := norm_nonneg _
  linarith only [early,later,gap,u]

theorem ends (test : BeamRows.Test d 0 b) (p : Seen T V E L) (v : Ready T V E f w)
    (h : Small V E) (ne : r ≠ s) (colors : Colors T E r s) : SixEdges.Ends (Pairs T E) := by
  obtain ⟨R,z,c,all⟩ := representatives ne colors h
  obtain ⟨_,a⟩ := rows p v h c
  intro y B t
  refine (test R le_rfl a).ends y B ?_
  intro x m
  obtain ⟨l,v,r,n⟩ := t x m
  exact ⟨all x y l,v,all x v r,n⟩

end
end Voronoi.OpenRays
