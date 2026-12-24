import Voronoi.Charges.Cost

/-!
# Choosing the recursion depth after the height is known
-/

namespace Voronoi.Charges

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {d : ℕ}

theorem price (b : ℕ) (s : Room x) (q : Tier.Rate .height 2 u) :
    Tier.Rate .height 2 (fun h => Joint.price b (Towers.logStar (3*(2*x h+2))) (x h) (u h)) :=
  (Tier.spatial (.const (Joint.cap (8*4+2))) (.const (Joint.layers b))
    ((Room.const 3).mul (((Room.const 2).mul s).add (.const 2)))).mul
      ((Rate.const 1).add ((Rate.const 2).mul q))

end
end Voronoi.Charges
