import Voronoi.Charges.Depth

/-!
# Cost of all suffix tests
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

theorem tape (b : ℕ) (s : Tier.Rate .height 2 u) (t : Tier.Rate .height 2 v) :
    Tier.Rate .height 2 (fun h => Tape.price b (depth h) h (u h) (v h)) :=
  ((lookup 3 (joint b s)).mul (.const 3)).add ((deadline (joint b s) t).mul (.const 4))

end
end Voronoi.Charges
