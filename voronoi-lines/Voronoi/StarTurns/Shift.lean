import Voronoi.StarTurns.Long

/-!
# From radius growth to a turn at the first contact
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

namespace Trace
variable (p : Trace T V E L Y c H)
include p

theorem move (q : Plan S w δ f code) (m : e ∈ E) (u : z ∈ E)
    (h : V false e = V false z) (r : 5 < i.val) (s : i < j)
    (c₀ : code (T.X i e) (T.l e).1 = τ) :
    Stations.Move S (Angular.axes f τ) (w (T.X i e)) (T.X i e) (T.l e).1 (T.X j z) (T.l z).1 := by
  have t := p.outer _ m i
  have y := p.outer _ u j
  have eq : (T.l z).1 = (T.l e).1 := p.copies.fixed false u m h.symm
  have v := p.shift m u h r j
  change 10*‖S.Q (T.X j z) (T.l z).1-S.Q (T.X i e) (T.l e).1‖ ≤ _ at v
  rw [eq] at v ⊢
  rw [← c₀]
  exact (q.turn _ t.mem _ t.left _ y.mem (eq ▸ y.left) v
    (p.rise _ m _ u h i j s)).move t.mem

theorem band (m : e ∈ E) (s : i < j) : S.r (T.X i e) ≤ 2*S.r (T.X j e) := by
  linarith only [p.rise _ m _ m rfl _ _ s,S.positive_r _ (p.outer _ m i).mem]

end Trace

end
end Voronoi.StarTurns
