import Voronoi.StarTurns.Signs

/-!
# The pinned test for thin nearly parallel families
-/

namespace Voronoi.StarTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows StationBands StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {a₀ w : Finset S.label → ℝ} {f : Frame R3} {code : Finset S.label → S.label → Bool}
variable {τ : Bool} {T₀ : Table S Z (ShortCore.span b 5)} {t₀ : Fin b ↪o Fin (ShortCore.span b 5)}

theorem test (q : Plan S w δ f code) (cfg : StationRows.Setup d b J M G δ) (le : M ≤ H)
    (a : 0 < ε) (u : ∀ i ∈ S.M, 201*S.d i < S.r i) (v : 2000 ≤ c*H) (L : ℕ) :
    StarSelect.Test S c B ε H L (size b) (cost b J L) :=
  fun p x y z => estimate (trace p x y z a u (cfg.big.trans le) v) q cfg le

def rows (g : Chords.RayGrid) (b : ℕ) := PinnedRadii.count g (size b)+1
def charge (g : Chords.RayGrid) (b J L : ℕ) := StarSelect.price g (size b) (cost b J L)

variable {γ : Type} {name : S.label → S.label → γ} {g : Chords.RayGrid}

theorem pinned {T : Table S Z (rows g b)}
    (z : StarInputs.Setup S c B A K R D ε) (s : StarInputs.Keys S name K)
    (q : Plan S w δ f code) (cfg : StationRows.Setup d b J M G δ) (le : M ≤ H)
    (h : StarSelect.Wide H R ε) (v : 2000 ≤ c*H)
    (p : Series T V E L S.d Y H) (r : StarSelect.Ready T E c B ε)
    (same : StarSelect.Synced name V E T.l) (pin : StarSelect.Pin T E Y H) :
    ThinAt V E (charge g b J L) :=
  StarSelect.graph (g:=g) (n:=size b) z s p h r same pin
    (test q cfg le z.pos z.limits.far v L)

end
end Voronoi.StarTurns
