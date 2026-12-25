import Voronoi.PinnedScale.Data

/-!
# Combining diameter growth with decay of the angular scale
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

theorem fan (h : Inside t l l') (gap : H ≤ G) (high : 1 ≤ H)
    (tall : ∀ i ∈ S.M, H*S.d i ≤ S.r i) (f : Fin m ↪o Fin b)
    (y : TurnDecay.Falls V E (slope (T.pick t) ∘ f) H) :
    PinnedRows.Fan (T.pick (f.trans t)) V E L Y K H :=
  ⟨p.restored (h.pick f) gap,high,tall,fun _ u => p.anchor (h.pick f) gap u,
    p.ring (h.pick f),y⟩

end Tagged

end
end Voronoi.PinnedScale
