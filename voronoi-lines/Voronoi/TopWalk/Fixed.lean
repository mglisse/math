import Voronoi.TopCost.Price
import Voronoi.StationRows.Test

/-!
# One choice of endpoint and sign on all rows
-/

namespace Voronoi.TopWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

structure Fixed (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (D₁ : Finset S.label → ℝ) (w : Finset S.label → S.label → S.label → ℝ)
    (Y : Z → R3) (c ε η R H : ℝ) (a₀ t₁ : Finset S.label → ℝ)
    (P₀ : Stations.Data S.label) (τ : Bool) : Prop
    extends Tight T V E L D₁ w Y H where
  ready : Powers.Ready S D₁ w c ε η R a₀ t₁ P₀
  big : 10000000 ≤ H
  sign : ∀ e ∈ E, ∀ i, P₀.code (T.X i e) (T.l e).1 = τ
  pin : ∀ e ∈ E, ∀ i j, H*dist (contact T i e false) (Y e) ≤ assigned T w j e

namespace Fixed
variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem positive : 0 < H := by linarith only [p.big]

theorem nonneg (m : e ∈ E) (i) : 0 ≤ assigned T w i e :=
  (mul_nonneg p.positive.le dist_nonneg).trans (p.pin e m i i)

theorem low (m : e ∈ E) (i) : assigned T w i e ≤ S.d (T.X i e) :=
  p.ready.limits.short (p.outer _ m i)

theorem high (m : e ∈ E) (i) : S.d (T.X i e) ≤ t₁ (T.X i e) :=
  Precision.diameter_le p.ready.measured (p.outer _ m i).mem

end Fixed

end
end Voronoi.TopWalk
