import Voronoi.Columns.Levels

/-!
# Unequal lengths with a single allowance for all shorter lists
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

open Agreement Repetition

theorem Budget.pad (v : Budget s n A p) (e : b ≤ n) (l : n ≤ b*2) : Budget s b A (2*p) := by
  intro α S F f g
  let G (i : ℕ) := if i < b then F i else ∅
  have cut {i a} (m : a ∈ G i) : i < b ∧ a ∈ F i := by
    by_cases h : i < b
    · exact ⟨h,by simpa [G,h] using m⟩
    · simp [G,h] at m
  have cov : Covers n S G := by
    intro i _ a m
    exact f i (cut m).1 (cut m).2
  have mark : Marked s n S G := by
    intro a u c w ne
    obtain ⟨D,r,h⟩ := g _ u _ w ne
    refine ⟨D,r,?_⟩
    intro i _ mi j _ mj
    exact h i (cut mi).1 (cut mi).2 j (cut mj).1 (cut mj).2
  have same : mass b F = mass b G := by
    apply sum_congr rfl
    intro i hi
    simp [G,mem_range.mp hi]
  have sub : mass b G ≤ mass n G := sum_le_sum_of_subset (range_mono e)
  rw [same,← mul_assoc]
  exact (sub.trans (v S G cov mark)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _)

theorem uniform (s r : ℕ) : ∃ (A : ℕ) (f : ℕ → ℕ), Bound r f ∧
    ∀ n b : ℕ, b ≤ n → Budget s b A (f n) := by
  obtain ⟨A,f,u,v⟩ := levels r s
  refine ⟨A,_,(Bound.const 2).mul (u.input (Bound.var.add (Bound.const 1))),?_⟩
  intro n b e
  by_cases z : b = 0
  · subst b
    exact (Budget.trivial 0 _).weaken (Nat.zero_le _) (Nat.zero_le _)
  have w : bits b ≤ n+1 := Nat.succ_le_succ ((Nat.log_le_self _ _).trans e)
  apply (v (n+1) _ w).pad (bits_large _).le
  rw [bits,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ z)

end
end Voronoi.Columns
