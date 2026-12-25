import Voronoi.MovingCuts.Tracks
import Voronoi.Log.Return

/-!
# Application to strict pair witnesses on one side of the separating plane
-/

namespace Voronoi.MovingCuts

open Finset Fast Compression Log Log.Cut Log.Cut.Overlap PlaneCuts ChangingRanks
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {h m k r b i j N n : ℕ} {D : Data α ι h}
variable {v w : α → β} {H : ι → ℝ} {e f : α} {S T E : Finset α}
open Alternation (Drawn draw)

open Exponent Exponent.Nearest LiftedSlice

variable [Fintype α] [Fintype ι] {R : ι → Layer v w R3}
variable {G : Gate R3} {A : β → Site R3} {s : β → Bool}

variable [LinearOrder ι] {L : ι → ℝ} {Y : ι → α → R3} {V : Finset β} {d : ℕ}

theorem step_bound (supply : Supply n m) (codes : Gate.Codes R3 d) (sk : Skew A)
    (simple : Function.Injective (fun e => (v e,w e)))
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ t e, Step G A V s (v e) (w e) (Y t e) (L t) (H t))
    (size : (Fintype.card α)^2 ≤ 2^h) (cap : 2^h ≤ Towers.tower r)
    (big : layers (Bool × Fin n) (Log.loss d) r ≤ Fintype.card ι) :
    Charged univ v w (cost (Bool × Fin n) (Fintype.card ι) (Log.loss d) r m) :=
  track_bound (R:=fun t => Layer.fixed G A s (Y t) (L t) (H t) sk simple)
    (G:=G) (A:=A) (s:=s) (H:=H) supply
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ size cap big
    (fun _ small _ many => Log.steps codes sk simple ord pass small many)

end
end Voronoi.MovingCuts
