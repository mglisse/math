import Voronoi.PinnedScale.Actual

/-!
# Selecting a series with separated angular scales
-/

namespace Voronoi.PinnedScale

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

namespace Tagged
variable (p : Tagged T V E L w Y G tag j₀ η K)
include p

theorem select (gap : H ≤ G) (high : 1 ≤ H) (tall : ∀ i ∈ S.M, H*S.d i ≤ S.r i)
    (delay : TurnDecay.Delay K H k) (pos : 0 < k) (many : TurnDecay.span b k+2 ≤ n) :
    ∃ t : Fin b ↪o Fin n, PinnedRows.Fan (T.pick t) V E L Y K H := by
  obtain ⟨t,l,l',h⟩ := inside many
  obtain ⟨f,y⟩ := TurnDecay.pass (m:=b) (p.ring h) delay pos le_rfl
  exact ⟨f.trans t,p.fan h gap high tall f y⟩

end Tagged

end
end Voronoi.PinnedScale
