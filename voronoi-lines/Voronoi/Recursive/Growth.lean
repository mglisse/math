import Voronoi.Recursive.Costs

/-!
# The cost is polynomial in the iterated length and the price on levels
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

variable {f l : ℕ → ℕ}

open Agreement.Bound

theorem earlier (a : Bound (r+1) f) : Bound r f := by
  obtain ⟨k,h⟩ := a.power_bound
  have t : Bound r (steps (r+1)) := by
    refine ((Bound.step r).add (const 1)).mono ?_
    intro m
    rw [Agreement.steps_succ,Repetition.bits]
    exact Nat.add_le_add_right (Nat.log_le_self ..) _
  exact ((t.add (const 2)).pow k).mono h

theorem join (b : ℕ) (u : Bound r f) (v : Bound r l) :
    Bound r (fun h => Plot.joinCost b (f h) (l h)) :=
  u.add (v.mul ((const 1).add (u.mul (const b))))

theorem series (b k : ℕ) (u : Bound r f) :
    Bound r (fun h => Plot.series b (f h) k) := by
  induction k with
  | zero => exact u
  | succ k ih => exact join _ u ih

theorem colours (b k : ℕ) (u : Bound r f) :
    Bound r (fun h => colourCost b (f h) k) := by
  induction k with
  | zero => exact series _ _ u
  | succ k ih => exact series _ _ ih

theorem unit (D : ℕ) (x : Bound r (fun h => Short.price b (f h))) (y : Bound r l) :
    Bound r (fun h => unitCost D b (f h) (l h)) :=
  (x.add (x.mul y)).mul (const _)

theorem factor_bound (D : ℕ) (height : Bound 0 f)
    (price : Bound r (fun h => Short.price b (f h))) :
    Bound r (fun h => factor D b (r+1) h (f h)) := by
  let k := moment b (r+1)
  have a : Bound r (fun h => bill k (r+1) (h+1)) :=
    (earlier (bill_bound k (r+1))).input (Bound.var.add (const 1))
  have p := unit D price (const 2)
  have q : Bound r (fun h => charge D b k (r+1) h (f h)) :=
    unit D price ((const 2).add ((const 2).mul a))
  have w : Bound r (fun h => treeCost D b k (r+1) h (f h)) :=
    series _ _ (p.mul ((const 1).add q))
  have t : Bound r (fun h => fee b (r+1) h (f h)) :=
    ((const 2).mul a).mul (((cost_height r).input height).pow b)
  have z : Bound r (fun h => expense D b (r+1) h (f h)) :=
    colours _ _ (join _ t (series _ _ (join _ w w)))
  exact (const _).add (z.mul (const _))

end
end Voronoi.Recursive
