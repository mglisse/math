import Voronoi.Pricing.Windows

/-!
# Inputs of a single step of the repetition argument
-/

namespace Voronoi.Pricing

open Finset Towers Ledger Recursive
open scoped Classical
noncomputable section

variable {a b c d k h n m j i r s t : ℕ}

open Repetition (bits)

structure Data where
  D : ℕ
  b : ℕ
  r : ℕ
  h : ℕ
  j : ℕ
  time : h ≤ tower r
  depth : 2^j ≤ tower r

def baseSize (x : Data) := x.D + x.b + 2^x.r

def old (x : Data) := bits (Short.price x.b x.j)

abbrev Small := Poly baseSize
abbrev Paid := Charge baseSize old

theorem packing : Small Data.D :=
  Poly.var.mono fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem intervals : Small Data.b :=
  Poly.var.mono fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem steps : Small (fun x => 2^x.r) :=
  Poly.var.mono fun _ => Nat.le_add_left ..

theorem rank : Paid (fun x => bill (moment x.b x.r) x.r (x.h+1)) :=
  bill_cost (moment_cost intervals steps) (Poly.log_of_exp steps) Data.time

theorem words : Paid (fun x => fee x.b x.r x.h x.j) :=
  fee_cost intervals steps Data.time Data.depth

theorem previous : Paid (fun x => Short.price x.b x.j) := Charge.old

end
end Voronoi.Pricing
