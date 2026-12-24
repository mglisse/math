import Voronoi.Ledger.Linear

/-!
# Rules for a cost whose binary length is linear in an earlier length
-/

namespace Voronoi.Ledger

open Finset Repetition
open scoped Classical
noncomputable section

variable {X : Type} {B W f g l : X → ℕ}
variable {a b c d k h n m j i r s t : ℕ}

def Charge (B W f : X → ℕ) : Prop := Linear B W (fun x => bits (f x))

theorem Charge.bit (a : Charge B W f) : Linear B W (fun x => bits (f x)) := a

theorem Poly.charge (a : Poly B f) : Charge B W f := a.bit.linear

theorem Charge.const (k : ℕ) : Charge B W (fun _ => k) := (Poly.const _).charge

theorem Charge.old : Charge B (fun x => bits (f x)) f := Linear.var

theorem Charge.mono (a : Charge B W f) (p : ∀ x, g x ≤ f x) : Charge B W g :=
  a.bit.mono fun x => bit_mono (p x)

theorem Charge.add (a : Charge B W f) (b : Charge B W g) : Charge B W (fun x => f x + g x) :=
  (a.bit.add b.bit).mono fun _ => bit_add ..

theorem Charge.mul (a : Charge B W f) (b : Charge B W g) : Charge B W (fun x => f x * g x) :=
  (a.bit.add b.bit).mono fun _ => bit_mul ..

theorem Charge.power (a : Charge B W f) (b : Poly B g) : Charge B W (fun x => f x ^ g x) :=
  ((a.bit.mul b).add (.const 1)).mono fun _ => bit_pow ..

theorem Charge.pow (a : Charge B W f) (k : ℕ) : Charge B W (fun x => f x ^ k) :=
  a.power (.const k)

theorem Charge.exp (a : Linear B W f) : Charge B W (fun x => 2^f x) :=
  (a.add (.const 1)).mono fun _ => (bit_pow_two _).le

end
end Voronoi.Ledger
