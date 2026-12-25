import Voronoi.TopTurns.Band

/-!
# Using an intervening return when the other label changes
-/

namespace Voronoi.TopTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem relay (m : e ∈ E) (u : z ∈ E) (h : V false e = V false z)
    (lo : 4 < i.val) (v : i < l) (d : l < j) :
    Move S (Angular.axes P₀.frame τ) (t₁ (T.X i e))
      (T.X i e) (T.l e).1 (T.X j z) (T.l z).1 := by
  have x := p.outer _ m i
  have y := p.outer _ u l
  have hi : 4 < l.val := lo.trans v
  have eq : (T.l e).1 = (T.l z).1 := p.copies.fixed false m u h
  have a := p.ready.predict x.mem x.left (p.sign e m i)
  have r := p.neighbors m u h lo l
  change 10*‖S.Q _ (T.l z).1-S.Q _ (T.l e).1‖ ≤ _ at r
  rw [eq] at a r ⊢
  exact Returns.relay_long p.ready.measured x.mem y (p.outer _ u j) a
    (p.ready.predict y.mem y.left (p.sign z u l)) r (p.neighbors (a:=false) u u rfl hi j)
    (p.long u hi d) (p.pressure m u h v)

end
end Voronoi.TopTurns
