import Voronoi.TravelTest.Sparse

/-!
# Observation count and the price of grouping
-/

namespace Voronoi.TravelTest

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h k B : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {V : ℕ → Motion χ} {E : Finset (S.label × S.label)}

open Tier Towers

theorem layers (p : MotionBound.Profile V) (m : ℕ) :
    Rate .height 0 (fun h => length (V h) m h) :=
  ((Rate.const _).mul ((p.need.add (.const 4)).add (TravelRate.length .height χ m))).add (.const 1)

theorem per_class (p : MotionBound.Profile V) (B m : ℕ) :
    Rate .height 1 (fun h => TravelBands.cost (V h) B m h) :=
  ((Rate.const (B*2)).mul (p.price (fun h => (V h).need))).add (TravelRate.bill .height χ m)

theorem fees (p : MotionBound.Profile V) (B m : ℕ) :
    Rate .height 1 (fun h => price (V h) B m h) :=
  (Rate.const 16).mul (((layers p m).exp _).mul (per_class p B m))

end
end Voronoi.TravelTest
