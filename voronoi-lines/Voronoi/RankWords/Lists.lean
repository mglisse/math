import Voronoi.RankWords.Offers

/-!
# Lists confined to one parent block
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

structure Entries (n h N : ℕ) (f : ℕ → ℕ) : Prop extends Trace n h f where
  valid : ∀ i < n, f i < N

def down (u : ℕ) (f : ℕ → ℕ) := fun i => f i / 2^u

theorem Entries.sub (e : Entries n h N f) (z : Rising m x) (q : ∀ i < m, x i < n) :
    Entries m h N (fun i => f (x i)) :=
  ⟨e.toTrace.sub z q,fun _ l => e.valid _ (q _ l)⟩

theorem Entries.children (e : Entries n h N f) (r : Rising n (down u f)) :
    Trace n h (down u f) := by
  refine ⟨r,fun i j t l => ?_⟩
  unfold down
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm (2^u),← pow_add]
  exact Synchrony.same_block (e.same i j t l) (Nat.le_add_right h u)

theorem Entries.visible (e : Entries n h N f) (r : Rising n (down u f))
    (p : 1 < n) (w : i < n) : down u f i ∈ anchors u N := by
  have a : 0 < f 1 / 2^u := (Nat.zero_le _).trans_lt (r 0 1 (by decide) p)
  have b : 1*2^u ≤ f 1 := (Nat.le_div_iff_mul_le (by positivity)).mp a
  exact anchor_mem (by simpa only [one_mul] using b.trans (e.valid _ p).le) (e.valid _ w)

theorem Entries.initial (z : Rising n f) (q : ∀ i < n, f i < N) (d : N ≤ 2^h) :
    Entries n h N f :=
  ⟨⟨z,fun _ _ t l => (Nat.div_eq_of_lt ((q _ (t.trans l)).trans_le d)).trans
    (Nat.div_eq_of_lt ((q _ l).trans_le d)).symm⟩,q⟩

end
end Voronoi.RankWords
