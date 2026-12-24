import Voronoi.Ledger.Charges
import Voronoi.Endpoint.Parts

/-!
# The second count enters a join with coefficient one on the log scale
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

open Endpoint.Plot

theorem bit_join (b r d : ℕ) :
    bits (joinCost b r d) ≤ bits d + (2*bits r + bits b + 1) := by
  have a := bit_add r (d*(1+r*b))
  have g := bit_mul d (1+r*b)
  have f := bit_add 1 (r*b)
  have t := bit_mul r b
  rw [show bits 1 = 1 by decide] at f
  unfold joinCost
  omega

theorem Charge.join (a : Charge B W f) (b : Charge B W g) (c : Charge B W l) :
    Charge B W (fun x => joinCost (f x) (g x) (l x)) :=
  b.add (c.mul ((Charge.const 1).add (b.mul a)))

end
end Voronoi.Ledger
