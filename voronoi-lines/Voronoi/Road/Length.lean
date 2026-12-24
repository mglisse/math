import Voronoi.Road.Moving

/-!
# The number of rows and the price of reading them
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

def length (m j : ℕ) := Fintype.card (Bool → Bool)*(2*Agreement.need (j+1) m+1)+1

def price (V : Motion χ) (b m j h : ℕ) :=
  16*(Fintype.card (Bool → Bool)^(length m j) *
    (Agreement.fees (Fintype.card (Tests b)) (j+1) m h * V.price V.need h))

open Tier

theorem length_cost (p : Rate μ 1 f) :
    Rate μ 1 (fun h => length (f h) (Rates.turns h)) :=
  ((Rate.const _).mul (((Rate.const 2).mul (Rates.need (Current.can_exp μ) p)).add (.const 1))).add (.const 1)

theorem price_cost (a : Current.Profile μ V) (b : ℕ) (p : Rate μ 1 f) :
    Rate μ 2 (fun h => price (V h) b (f h) (Rates.turns h) h) :=
  (Rate.const 16).mul (((length_cost p).exp _).mul
    ((Rates.sync (Current.can_exp μ) _ p).mul (a.cap _)))

end
end Voronoi.Road
