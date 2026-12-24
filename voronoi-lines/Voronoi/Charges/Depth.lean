import Voronoi.Charges.Price

/-!
# Depth for a schedule of three rows per mark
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

def depth (h : ℕ) := Towers.logStar (3*(2*Tape.height h+2))

theorem joint (b : ℕ) (q : Tier.Rate .height 2 u) :
    Tier.Rate .height 2 (fun h => Joint.price b (depth h) (Tape.height h) (u h)) :=
  price b (((Room.const 2).mul Room.var).add (.const 2)) q

end
end Voronoi.Charges
