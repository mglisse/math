import Voronoi.BoxKeys.Test

/-!
# A polynomial length and a single exponential price
-/

namespace Voronoi.BoxKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet Tier GraphCopies PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

theorem poly (d m k : ℕ) : Rate .height 0 (length d m k) :=
  ((Rate.const k).mul (SlabWalk.required_rate _ d m)).add (.const 1)

theorem single (d m k L : ℕ) : Rate .height 1 (cost d m k L) :=
  (((poly d m k).exp 2).mul (.const k)).mul
    ((Rate.const ((L+1)^2)).mul (PlaneCopies.price_rate _ d m))

end
end Voronoi.BoxKeys
