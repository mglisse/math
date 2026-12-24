import Voronoi.Charges.Input
import Voronoi.Tape.Price

/-!
# The two polynomial terms in the suffix argument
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

theorem lookup (a) {l : ℕ → ℕ} (p : Tier.Rate .height d l) :
    Tier.Rate .height d (fun h => Lookup.cost a (l h)) := by
  have x : Tier.Rate .height d (fun h => 2 * Lookup.fee (l h)) :=
    (Rate.const 2).mul ((Rate.const 4).mul
      (((Rate.const 4).mul ((Rate.const 2).mul p)).add (Rate.const 2)))
  exact x.add ((Rate.const (a*a*2)).mul (x.mul x))

theorem deadline {l g : ℕ → ℕ} (p : Tier.Rate .height d l) (q : Tier.Rate .height d g) :
    Tier.Rate .height d (fun h => Deadline.cost (l h) (g h)) := by
  have x : Tier.Rate .height d (fun h => Menu.rate (16*l h)) :=
    (Rate.const 4).mul (((Rate.const 4).mul ((Rate.const 16).mul p)).add (Rate.const 2))
  exact ((((Rate.const 1).add x).add x).mul q).add (((Rate.const 2).mul x).mul x)

end
end Voronoi.Charges
