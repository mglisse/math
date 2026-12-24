import Voronoi.Recursive.Growth

/-!
# One descent from times to levels
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

def shortHeight (h : ℕ) := Repetition.bits (h+1)

theorem short_bound : Bound 0 shortHeight :=
  earlier (Bound.var.add (Bound.const 1)).log

def lift (D b r h : ℕ) :=
  factor D (b+1) r h (shortHeight h) * (1+priceTest (D*2) b)

theorem allowance {X Y T W : ℕ} (a : T ≤ X * (Y + L*C*W)) :
    T ≤ (X*(1+L)) * Y + (X*(1+L)) * C * W := by
  refine a.trans ?_
  rw [show (X*(1+L))*Y + X*(1+L)*C*W = X*(Y+L*C*W)+(X*L*Y+X*C*W) by ring]
  exact Nat.le_add_right ..

theorem descend (pack : Packing ℕ (8*1+2) D) (p : 0 < b) (r h : ℕ) :
    Estimate b (2^h) (lift D b r h) (lift D b r h) := by
  apply estimate
  intro α ι _ _ _ _ U A P C size sub lim q
  exact allowance (occurrence_count le_rfl pack (comparable A) q (show 2 ≤ b+1 by omega)
    (test sub lim (D*2)) ((levels size).trans (Repetition.bits_large (h+1)).le)
    size sub r)

theorem improve (p : 0 < b) (a : Bound r (Short.price (b+1))) :
    Bound (r+1) (Short.price b) := by
  obtain ⟨D,pack⟩ := packing_nat (8*1+2)
  have f : Bound (r+1) (fun h => Short.price (b+1) (shortHeight h)) :=
    a.later.input (Bound.var.add (Bound.const 1))
  have g : Bound (r+1) (lift D b (r+2)) :=
    (factor_bound D short_bound f).mul (Bound.const _)
  exact g.mono fun h => Nat.find_min' _ (descend pack p (r+2) h)

end
end Voronoi.Recursive
