import Voronoi.Radix.Logs

/-!
# The ratio for pairs and for the full diagram
-/

namespace Voronoi.Radix

open Finset Repetition
open scoped Classical
noncomputable section

variable {h j i a b x y k m n u v : ℕ}

open Agreement
open Exponent Exponent.Count Nearest Arbitrary

variable {r : ℕ} {f g : ℕ → ℕ}

theorem transfer_real {w c : ℝ} (hn : 1 ≤ n) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (a : w * divisor (Budget.levels n) ≤ c * steps 2 n * steps r n) :
    w ≤ 4 * c * lineLog 2 n * lineLog r n / lineLog 3 n := by
  have p := Ranges.real_min 3 n
  have q : 0 ≤ lineLog 2 n := le_trans (by norm_num) (Ranges.real_min 2 n)
  apply (le_div_iff₀ (by linarith : 0 < lineLog 3 n)).mpr
  calc
    _ ≤ w * (4 * divisor (Budget.levels n)) := mul_le_mul_of_nonneg_left (third hn) hw
    _ = 4 * (w * divisor (Budget.levels n)) := mul_left_comm ..
    _ ≤ 4 * (c * steps 2 n * steps r n) := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = 4 * c * steps 2 n * steps r n := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (Ranges.real_bound 2 hn) (by positivity)) (Ranges.real_bound r hn)
        (by positivity) (by positivity)

theorem per_pair (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ L : α → Site R3, Skew L → ∀ M, Family L M 1 →
        (M.card : ℝ) ≤ C * (support M).card * lineLog 2 n * lineLog r n / lineLog 3 n := by
  obtain ⟨g,a,s⟩ := skew (r+1)
  obtain ⟨C,p,b⟩ := Ranges.absorb a
  refine ⟨4*(9*C),by positivity,?_⟩
  intro n hn α _ _ h l L q M m
  rw [mul_assoc 4]
  apply transfer_real hn (by positivity) (by positivity)
  have w := Nat.mul_le_mul_right (divisor (Budget.levels n)) (s n h l L q M m)
  have u := Nat.mul_le_mul_right (support M).card (Nat.mul_le_mul (round n) (b n hn))
  have a : M.card * divisor (Budget.levels n) ≤ 9 * C * (support M).card * steps 2 n * steps r n := by
    linarith only [w,u]
  exact_mod_cast a

theorem combined (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card : ℝ)^2 * lineLog 2 L.card * lineLog r L.card / lineLog 3 L.card := by
  obtain ⟨C,c,f⟩ := integer r
  refine ⟨4*C,by positivity,?_⟩
  intro L l m
  obtain ⟨x,u,v,w⟩ := f L l m
  refine ⟨x,u,v,?_⟩
  have hn := Finset.card_pos.mpr l
  rw [mul_assoc 4]
  apply transfer_real hn (by positivity) (by positivity)
  exact_mod_cast w

end
end Voronoi.Radix
