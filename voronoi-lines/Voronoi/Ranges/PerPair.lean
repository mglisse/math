import Voronoi.Ranges.Logs
import Voronoi.Once
import Voronoi.Needle.Tested

/-!
# Exact and tested triples at all smaller sizes
-/

namespace Voronoi.Ranges

open Exponent.Budget Repetition Agreement
noncomputable section

variable {r n m j h k d : ℕ} {f g : ℕ → ℕ}

open Exponent Exponent.Count Nearest Arbitrary

theorem tested (r : ℕ) :
    ∃ g, Bound r g ∧ ∀ n, Shadow.TripleCost n (bits (levels n) * g (levels n)) := by
  obtain ⟨f,s,v⟩ := AngularOrder.triples_at (some Germ.limit) r
  obtain ⟨g,b,h⟩ := majorant s
  refine ⟨_,(Bound.const 16).mul b,fun n =>
    Needle.tested_of_price (f:=f) v (h (levels n)) ?_⟩
  exact (mul_left_comm ..).le

theorem skew (r : ℕ) :
    ∃ g, Bound r g ∧ ∀ n, Shadow.SkewCost n (bits (levels n) * g (levels n)) := by
  obtain ⟨f,s,v⟩ := AngularOrder.triples_at none r
  obtain ⟨g,b,h⟩ := majorant (s.scale 256)
  exact ⟨g,b,fun n => Needle.skew_of_price (f:=f) v (h (levels n))⟩

theorem per_pair (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ M, Family L M 1 →
        (M.card : ℝ) ≤ C * (support M).card * lineLog 2 n * lineLog r n := by
  obtain ⟨g,a,s⟩ := skew (r+1)
  obtain ⟨C,p,b⟩ := absorb a
  refine ⟨3*C,by positivity,?_⟩
  intro n hn α _ _ h l L q M m
  have t := (s n h l L q M m).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (height_bits n) (b n hn)))
  calc
    _ ≤ 3*(C:ℝ) * (support M).card * steps 2 n * steps r n := by
      exact_mod_cast t.trans_eq (by ring :
        3*steps 2 n*(C*steps r n)*(support M).card =
          3*C*(support M).card*steps 2 n*steps r n)
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (real_bound 2 hn) (by positivity))
        (real_bound r hn) (Nat.cast_nonneg _) (by
          have := real_min 2 n
          have : 0 ≤ lineLog 2 n := by linarith
          positivity)

end
end Voronoi.Ranges
