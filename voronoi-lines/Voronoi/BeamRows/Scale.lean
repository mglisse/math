import Voronoi.BeamRows.Rows

/-!
# The first and last rows leave room to choose the level
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

variable {Y : Fin n → G.edge → E}

def choices (q : ℕ) := (9*q+6)^2+(9*q+6)^2+1

structure Visits (G : TestGraph S q) (f : Frame E) (O : E) (Y : Fin n → G.edge → E) :
    Prop extends Rows f O Y (fun i e => (G.A (G.l e)).foot (Y i e))
      (fun i e => (G.B (G.m e)).foot (Y i e)) where
  win : ∀ i e, Mixed.Win G.A G.B (G.l e) (G.m e) (Y i e)

theorem Visits.blocks (p : Visits G f O Y) (t : Fin (choices q+1) ↪o Fin n)
    (path : ∀ e, JoinedIn (domain G.A G.B (G.l e) (G.m e) f O) (Y (t 0) e)
      (Y (t (Fin.last (choices q))) e)) : SixEdges.Blocks G := by
  obtain ⟨b,v,u,g⟩ := p.heights
  let L (i : Fin (choices q)) := 100*b (t i.castSucc)
  obtain ⟨e,_⟩ := G.exists_edge
  have h (i j : Fin n) (l : i < j) : 1000*b i < b j := by
    exact (g i j l e).trans_le ((min_le_max ..).trans (u j e))
  have more : Fintype.card G.I ^ 2 + Fintype.card G.J ^ 2 < choices q :=
    Nat.lt_succ_of_le (Nat.add_le_add (Nat.pow_le_pow_left G.capL _) (Nat.pow_le_pow_left G.capR _))
  have order (i j) (l : i < j) : 2*L i < L j/4 := by
    have d := h _ _ (t.strictMono (Fin.castSucc_lt_castSucc_iff.mpr l))
    unfold L
    linarith only [d,v (t i.castSucc)]
  obtain ⟨k,w⟩ := SideRails.free G.A G.B f O L more order
  have small : b (t 0) ≤ L k/100 := by
    unfold L
    rcases (Fin.zero_le k.castSucc).eq_or_lt with l|l
    · rw [←l]; linarith
    linarith only [v (t 0),h _ _ (t.strictMono l)]
  have l := t.strictMono (Fin.castSucc_lt_last k)
  apply RailSlice.order G (by unfold L; exact mul_pos (by norm_num) (v _)) w path
  · intro z
    exact (max_le_iff.mp ((u (t 0) z).trans small)).1
  · intro z
    exact (max_le_iff.mp ((u (t 0) z).trans small)).2
  · intro z
    unfold L
    linarith only [(lt_min_iff.mp (g _ _ l z)).1,v (t k.castSucc)]
  intro z
  unfold L
  linarith only [(lt_min_iff.mp (g _ _ l z)).2,v (t k.castSucc)]

end
end Voronoi.BeamRows
