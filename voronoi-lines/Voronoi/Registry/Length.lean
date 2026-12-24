import Voronoi.Charges.Tape
import Voronoi.Spots.Obtain

/-!
# Price of a list of representatives
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

theorem charge {u : ℕ → ℕ} (a : Tier.Rate .height 2 u) :
    Tier.Rate .height 2 (fun h => Spots.bill (u h)) :=
  (Rate.const _).mul ((((Rate.const _).mul a).mul
    (.const _)).mul ((Rate.const _).add ((Rate.const _).mul
      ((Rate.const _).mul a))))

theorem length (a : Current.Profile .height V) (F : ℕ) :
    Tier.Rate .height 1 (fun h => Spots.length F (V h).need) :=
  (Rate.const 2).mul ((Rates.space (.const F) a.need).add (.const 1))

theorem expense (a : Current.Profile .height V) (F : ℕ) :
    Tier.Rate .height 2 (fun h => Depot.expense (Spots.length F (V h).need) h
      (Orders.density ((V h).price (V h).need h))) :=
  Rates.expense (length a F) (a.price _).density

end
end Voronoi.Registry
