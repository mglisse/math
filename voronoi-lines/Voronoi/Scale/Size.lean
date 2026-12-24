import Voronoi.Transit.Inside
import Voronoi.Ratios.Rows
import Voronoi.Annular.Count

/-!
# Doubling the row budget for the two endpoints
-/

namespace Voronoi.Scale

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open Precision ShortPairs Powers

def length (V : Motion χ) (n D : ℕ) :=
  Early.length V D (Annular.size V n)

theorem rows (pv : Current.Profile .height V) (a : Tier.Rate .height 1 x) (D : ℕ) :
    Tier.Rate .height 1 (fun h => length (V h) (x h) D) :=
  Launch.blocks pv (.const D) (Launch.wide pv ((Tier.Rate.const 2).mul (Launch.rows pv a)))

theorem expense (pv : Current.Profile .height V) (a : Tier.Rate .height 1 x) (t : Tier.Rate .height 2 (fun h => u h h)) :
    Tier.Rate .height 2 (fun h => Early.cost (V h) (Annular.cost (V h) (x h) (u h)) h) :=
  Launch.early pv (u:=fun h => Annular.cost (V h) (x h) (u h))
    (Launch.combined pv ((Tier.Rate.const 2).mul (Launch.rows pv a)) (u:=fun h => Powers.cost (V h) (x h) (u h))
      (Launch.cost pv a t))

end
end Voronoi.Scale
