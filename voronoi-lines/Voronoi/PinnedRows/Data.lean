import Voronoi.TurnDecay.Pass
import Voronoi.RadialKeys.Series
import Voronoi.AngularRows.Graph

/-!
# Pinned contacts with decreasing angular scale
-/

namespace Voronoi.PinnedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

def slope (T : Table S Z n) (i : Fin n) (e : Z) := S.d (T.X i e)/S.r (T.X i e)

/-- Left contacts remain close to the anchor on all the scales used
on their edge. Their normals separate on the scale d/r of the earlier
mark. Both diameter and reciprocal angular scale increase along stars. -/
structure Fan (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (Y : Z → R3) (K G : ℝ) : Prop extends RadialKeys.Series T V E L S.d Y G where
  large : 1 ≤ G
  tall : ∀ i ∈ S.M, G*S.d i ≤ S.r i
  pin : ∀ e ∈ E, ∀ i j, G*‖contact T i e false-Y e‖ ≤ S.d (T.X j e)
  ring : TurnDecay.Data V E (normalAt T) (slope T) K
  drop : TurnDecay.Falls V E (slope T) G

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem restrict (s : F ⊆ E) (t : Fin b ↪o Fin n) : Fan (T.pick t) V F L Y K G :=
  ⟨p.toSeries.restrict s t,p.large,p.tall,fun _ m i j => p.pin _ (s m) (t i) (t j),
    p.ring.pick s t,p.drop.pick s t⟩

theorem pg : 0 < G := zero_lt_one.trans_le p.large

theorem pk : 0 < K := p.ring.positive

end Fan

end
end Voronoi.PinnedRows
