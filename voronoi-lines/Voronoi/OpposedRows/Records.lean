import Voronoi.OpposedRows.Comparison

/-!
# Reserving the first observation to separate the two sides
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

variable {R : TestGraph S 0} {z₀ : R.edge → Z}

variable {T : Table S Z (b+1)}

theorem rows (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (g : Spread T V E) (opp : σ true ≠ σ false)
    (h : Small V E) (c : Represents T E R z₀) :
    ∃ (f : Frame R3) (A : ℝ), RisingRows.Observed R f A (HeightPaths.Roof.flat (202*D))
      (fun (i : Fin b) e => T.X i.succ (z₀ e)) := by
  obtain ⟨x,m⟩ := h.used
  have v := p.outer x m 0
  obtain ⟨f,eq,pole⟩ := u.frame v.mem v.left (σ false)
  refine ⟨f,inner ℝ (contact T 0 x false) f.e,⟨?_,?_⟩,fun i e => c.hit p i.succ e⟩
  · intro i e
    rw [c.left,c.right]
    exact inside p u w opp eq pole (h.near x m _ (c.mem e)) (Fin.succ_pos i)
  intro i j ij e z
  rw [c.left,c.right,c.left j.succ z,c.right j.succ z]
  exact ahead p u w g opp eq pole (h.near _ (c.mem e) _ (c.mem z))
    (Fin.succ_lt_succ_iff.mpr ij)

theorem ends (test : RisingRows.Test d 0 b) (p : Seen T V E L) (u : High S U D)
    (w : Ordered T V E U σ 4) (g : Spread T V E) (opp : σ true ≠ σ false)
    (h : Small V E) (ne : r ≠ s) (colors : Colors T E r s) : SixEdges.Ends (Pairs T E) := by
  obtain ⟨R,z,c,all⟩ := representatives ne colors h
  obtain ⟨_,_,a⟩ := rows p u w g opp h c
  intro y B t
  refine (test R le_rfl a).ends y B ?_
  intro x m
  obtain ⟨l,v,r,n⟩ := t x m
  exact ⟨all x y l,v,all x v r,n⟩

end
end Voronoi.OpposedRows
