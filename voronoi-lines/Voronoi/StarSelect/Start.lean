import Voronoi.StarSelect.Pin

/-!
# Supplying a spare observation for each edge
-/

namespace Voronoi.StarSelect

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {g : Chords.RayGrid}
variable {T' : Table S Z (n+1)} {l₀ : ℕ} {O₀ : β → R3}

def rest (T : Table S Z (n+1)) (e : Z) (i : Fin n) := T.X i.succ e

theorem gaps (p : Series T' V E L S.d Y H) (h : Wide H R ε) (m : e ∈ E) (u : z ∈ E)
    (a : V false e = V false z) :
    StarInputs.Gaps S R (T'.X 0 e) (T'.X 0 z) (rest (S:=S) T' e) (rest (S:=S) T' z) := by
  have t := (p.weaken h.grow).later
  exact ⟨fun i => t false _ m _ u a _ _ (Fin.succ_pos i),
    fun i => t false _ u _ m a.symm _ _ (Fin.succ_pos i),
    fun _ _ i => t false _ m _ u a _ _ (Fin.succ_lt_succ_iff.mpr i),
    fun _ _ i => t false _ u _ m a.symm _ _ (Fin.succ_lt_succ_iff.mpr i)⟩

theorem input (p : Series T' V E L S.d Y H) (h : Wide H R ε)
    (o : Origins T' V E H O₀) (r : Ready T' E c B ε) (m : e ∈ E) :
    StarInputs.Input (S.inUnits (O₀ (V false e)) one_pos) c B R ε
      (T'.l e).1 (T'.l e).2 (T'.X 0 e) (rest (S:=S) T' e) := by
  have l := gaps p h m m rfl
  exact StarInputs.prepare (S:=S) (I:=rest (S:=S) T' e) (p.outer _ m 0) (o.near h.high m 0 0)
    (fun i => p.outer _ m i.succ) (fun i => r _ m i.succ) l.start l.gap
    (fun i => o.near h.high m i.succ 0) (fun i j => o.tight h m i.succ j.succ (p.pos m j.succ))

end
end Voronoi.StarSelect
