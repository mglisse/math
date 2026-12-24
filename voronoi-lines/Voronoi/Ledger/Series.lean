import Voronoi.Ledger.Join

/-!
# An arbitrary number of successive joins
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

open Endpoint.Plot

theorem bit_series (b r k : ℕ) :
    bits (series b r k) ≤ (2*bits r + bits b + 1)*(k+1) := by
  induction k with
  | zero => rw [series,zero_add,mul_one]; omega
  | succ k ih =>
    rw [series,mul_add,mul_one]
    exact (bit_join ..).trans (Nat.add_le_add_right ih _)

theorem Charge.series (a : Charge B W f) (b : Charge B W g) (c : Poly B l) :
    Charge B W (fun x => Endpoint.Plot.series (f x) (g x) (l x)) :=
  ((((b.bit.left (.const 2)).add a.bit).add (.const 1)).mul
    (c.add (.const 1))).mono fun _ => bit_series ..

end
end Voronoi.Ledger
