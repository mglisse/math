import Voronoi.Short.Slow

/-!
# Cost estimates stable under the operations of the counting proof

The order argument uses only constants, sums, products and a price
for repetitions. Keeping this list explicit lets the same geometric
proof use any bound on those prices.
-/

namespace Voronoi.Short

class Costs (B : (ℕ → ℕ) → Prop) : Prop where
  constant (a : ℕ) : B (fun _ => a)
  add {f g} : B f → B g → B (fun h => f h + g h)
  mul {f g} : B f → B g → B (fun h => f h * g h)
  repetition (b : ℕ) : B (price b)

instance : Costs Slow where
  constant := Slow.const
  add := Slow.add
  mul := Slow.mul
  repetition := Slow.repeatPrice

namespace Costs

variable {B : (ℕ → ℕ) → Prop} [Costs B] {f : ℕ → ℕ}

theorem pow (hf : B f) (k : ℕ) : B (fun h => (f h)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact constant 1
  | succ k ih => simp only [pow_succ]; exact mul ih hf

theorem fee (hf : B f) : B (fun h => Orders.fee (f h)) := by
  have p := add (mul (constant 4) hf) (constant 4)
  exact mul (mul (constant 16) hf) (pow (mul (constant 4) (mul (constant 4) p)) 2)

theorem density (hf : B f) : B (fun h => Orders.density (f h)) :=
  mul (constant 2) (mul hf (constant _))

theorem layer (b : ℕ) {g : ℕ → ℕ} (a : B f) (c : B g) :
    B (fun h => f h * (price b h * (g h + 1) + 1)) :=
  mul a (add (mul (repetition b) (add c (constant 1))) (constant 1))

end Costs
end Voronoi.Short
