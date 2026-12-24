import Voronoi.Radix.Cost
import Voronoi.Rulings.Costs

/-!
# A common bound for tested triples at all sample sizes
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

open Agreement
open Exponent Exponent.Count Nearest Arbitrary

variable {r : ℕ} {f g : ℕ → ℕ}

theorem tested (r : ℕ) :
    ∃ g, Bound r g ∧ ∀ n, Shadow.TripleCost n (unitCost (Budget.levels n) * g (Budget.levels n)) := by
  obtain ⟨f,s,v⟩ := AngularOrder.triples_at (some Germ.limit) r
  obtain ⟨g,b,h⟩ := majorant s
  refine ⟨_,(Bound.const 16).mul b,fun n =>
    Needle.tested_of_price (f:=f) v (h (Budget.levels n)) ?_⟩
  exact (mul_left_comm ..).le

theorem skew (r : ℕ) :
    ∃ g, Bound r g ∧ ∀ n, Shadow.SkewCost n (unitCost (Budget.levels n) * g (Budget.levels n)) := by
  obtain ⟨f,s,v⟩ := AngularOrder.triples_at none r
  obtain ⟨g,b,h⟩ := majorant (s.scale 256)
  exact ⟨g,b,fun n => Needle.skew_of_price (f:=f) v (h (Budget.levels n))⟩

end
end Voronoi.Radix
