import Voronoi.RankWords.Anchors

/-!
# All rank proposals at a sequence of resolutions
-/

namespace Voronoi.RankWords

open Finset TwinPaths
open Agreement (Rising)
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q H K M N : ℕ}
variable {f g x y : ℕ → ℕ} {R S : ℕ → ℕ → Prop}
open Recursive (lower bill sufficient)
open Repetition (words words_size mem_words)

/-- At the last resolution the children have size one. -/
def nextHeight (k r h : ℕ) := if r = 0 then 0 else lower k h

abbrev Word (k : ℕ) := Fin k → ℕ

def propose (k : ℕ) : ℕ → ℕ → ℕ → Finset (Word k)
  | 0, h, N => offers k h 0 N
  | r+1, h, N => offers k h (lower k h) N ∪ propose k r (lower k h) N

theorem cost (k r h N : ℕ) :
    (propose k r h N).card ≤ 2*3^k*bill k r h*N := by
  induction r generalizing h with
  | zero =>
    have e := anchor_cost 0 N
    rw [pow_zero,mul_one] at e
    rw [propose,bill]
    exact (offer_cost k h 0 N).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)).trans_eq (by ring))
  | succ r ih =>
    rw [propose,bill]
    refine (card_union_le ..).trans ?_
    exact (Nat.add_le_add (fee k h N) (ih (lower k h))).trans_eq (by ring)

theorem top (k r h N : ℕ) : offers k h (nextHeight k r h) N ⊆ propose k r h N := by
  cases r with
  | zero => exact Subset.rfl
  | succ r => exact subset_union_left

theorem rest (k r h N : ℕ) : propose k r (lower k h) N ⊆ propose k (r+1) h N :=
  subset_union_right

end
end Voronoi.RankWords
