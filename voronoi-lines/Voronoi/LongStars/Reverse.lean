import Voronoi.LongStars.Gap

/-!
# Either endpoint may be the pinned one
-/

namespace Voronoi.LongStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {f : Frame R3}
variable {w : Finset S.label → ℝ} {code : Finset S.label → S.label → Bool}
variable {g : Chords.RayGrid} {P₀ : S.label × S.label → Prop}
variable {p : Setup d c R ε}

theorem ready_swap (r : StarSelect.Ready T E c B ε) :
    StarSelect.Ready (swap T) E c B ε :=
  fun _ m i O s l => (r _ m i O s l).symm

theorem single {T : Table S Z p.entries}
    (z₀ : StarInputs.Setup S c B A K R D ε) (keys : StarInputs.Keys S name K)
    (plan : StarTurns.Plan S w p.δ f code)
    (s : Series T V E L S.d Y p.gap) (r : StarSelect.Ready T E c B ε)
    (sync : StarSelect.Synced name V E T.l)
    (pin : ∀ e ∈ E, ∀ i, Stays T S.d Y p.gap e i a) :
    ThinAt V E (StarTurns.charge p.grid p.b p.J L) := by
  cases a
  · exact StarTurns.pinned (g:=p.grid) z₀ keys plan p.cfg p.high p.wide p.margin s r sync pin
  exact flip_thin (StarTurns.pinned (g:=p.grid) z₀ keys plan p.cfg p.high p.wide p.margin
    (series s) (ready_swap r) sync.swap pin)

end
end Voronoi.LongStars
