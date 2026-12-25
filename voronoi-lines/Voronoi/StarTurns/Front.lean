import Voronoi.StarTurns.Shift

/-!
# The hypotheses for the long chord argument at the other vertex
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

theorem front (q : Plan S w δ f code) (l : 2*G ≤ H)
    (r : ∀ i, 5 < (t i).val) (sign : ∀ e ∈ E, ∀ i, code (T.X i e) (T.l e).1 = τ) :
    Front (T.pick t) V E L w (Angular.axes f τ) G δ := by
  refine ⟨p.toSeen.pick t,Stations.axes_caps q.caps τ,q.high,p.short,?_,?_,
    fun _ _ m _ u h i j o => p.near_core m u h (t i) o (r j) q l,
    fun _ m _ _ lt => p.band m (t.strictMono lt),
    fun _ m _ u h i _ lt => p.move q m u h (r i) (t.strictMono lt) (sign _ m _)⟩
  · intro e m i j
    have x := p.outer _ m (t i)
    have y := p.outer _ m (t j)
    exact q.cap _ x.mem _ x.left _ y.mem _ y.left
  intro e m
  have x := p.core _ m
  exact q.align _ x.mem _ x.right _ x.mem _ x.left

end Trace

end
end Voronoi.StarTurns
