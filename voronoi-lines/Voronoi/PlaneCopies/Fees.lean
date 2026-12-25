import Voronoi.PlaneCopies.Slabs
import Voronoi.TravelRate.Cost

/-!
# The polynomial lengths and single exponential price
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

open Tier

theorem rounds_rate (μ : Basis) : Rate μ 0 rounds :=
  (Tier.height μ).add (.const 11)

theorem distance_rate (μ : Basis) : Rate μ 0 distance :=
  TravelRate.radius (((Rate.const 11).mul (rounds_rate μ)).add (.const 1))

theorem count_rate (μ : Basis) (d m : ℕ) : Rate μ 0 (count d m) :=
  TravelRate.stages (rounds_rate μ) (.const (SlicePlans.loss d m))

theorem price_rate (μ : Basis) (d m : ℕ) : Rate μ 1 (price d m) :=
  (Rate.const 16).mul (TravelRate.price (count_rate μ d m) (rounds_rate μ))

theorem count_pos (d m h : ℕ) : 0 < count d m h := Nat.succ_pos _

def Sized (S : Sample R3 (some d)) (Z : Type) [Fintype Z] (h : ℕ) :=
  S.n ≤ 2^h ∧ Fintype.card (ContactOrder.Time S) ≤ 2^h ∧
  logStar (Fintype.card (Bool × Z))+2 ≤ rounds h

theorem Sized.bound [Fintype Z] (p : Sized S Z h) :
    logStar (Fintype.card (Bool × Z))+2 ≤ rounds h := p.2.2

end
end Voronoi.PlaneCopies
