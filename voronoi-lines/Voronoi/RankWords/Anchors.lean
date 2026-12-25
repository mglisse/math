import Voronoi.TwinPaths.Paths

/-!
# Paths from the children of a block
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

def anchors (u N : ℕ) :=
  if 2^u ≤ N then range (N/2^u+1) else ∅

theorem anchor_cost (u N : ℕ) : (anchors u N).card * 2^u ≤ 2*N := by
  unfold anchors
  split
  next b =>
    rw [card_range,add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) b
  simp

theorem anchor_mem (s : 2^u ≤ N) (p : i < N) : i/2^u ∈ anchors u N := by
  rw [anchors,if_pos s]
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right p.le))

def offers (k h u N : ℕ) :=
  (anchors u N).biUnion fun z =>
    (words k (fan h z)).image fun w => fun i => w i * 2^u

theorem offer_cost (k h u N : ℕ) :
    (offers k h u N).card ≤ (anchors u N).card * h^k * 3^k := by
  rw [mul_assoc,← mul_pow,← smul_eq_mul,← sum_const]
  refine card_biUnion_le.trans (sum_le_sum fun z _ => card_image_le.trans ?_)
  rw [words_size]
  exact Nat.pow_le_pow_left (fan_size _ _) k

theorem fee (k h N : ℕ) :
    (offers k h (lower k h) N).card ≤ 2*3^k*N := by
  apply (offer_cost ..).trans
  have b := sufficient k h
  have e := (Nat.mul_le_mul_left (anchors _ N).card b).trans (anchor_cost _ N)
  rw [mul_right_comm 2 (3^k) N]
  exact Nat.mul_le_mul_right _ e

end
end Voronoi.RankWords
