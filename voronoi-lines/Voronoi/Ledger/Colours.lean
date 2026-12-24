import Voronoi.Ledger.Series
import Voronoi.Recursive.Colours

/-!
# The charge for all ranges of ranks
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

open Recursive

theorem bit_colours (b r k : ℕ) :
    bits (colourCost b r k) + bits b + 1 ≤ (bits r + bits b + 1)*6^(k+1) := by
  induction k with
  | zero =>
    rw [colourCost,zero_add,pow_one]
    have := bit_series b r 2
    omega
  | succ k ih =>
    rw [colourCost,pow_succ,←mul_assoc]
    have := bit_series b (colourCost b r k) 2
    omega

theorem Charge.colours (a : Charge B W f) (b : Charge B W g)
    (c : Poly B (fun x => 2^(l x))) :
    Charge B W (fun x => colourCost (f x) (g x) (l x)) := by
  refine (((b.bit.add a.bit).add (.const 1)).mul
    ((c.exp_base 6).mul (.const 6))).mono fun x => ?_
  dsimp only
  rw [←pow_succ]
  exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (bit_colours ..))

end
end Voronoi.Ledger
