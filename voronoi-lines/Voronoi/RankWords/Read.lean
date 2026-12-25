import Voronoi.RankWords.Fit

/-!
# Lifting cuts in child numbers to ranks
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
variable {A B C D : Finset (Word k)} {z w : Word k}

theorem read (p : a ∈ anchors u N) (l r : Word k)
    (q : ∀ i, Hits h a (down u f (l i)) (down u f (r i))) :
    ∃ z ∈ offers k h u N, ∀ i, f (l i) < z i ∧ z i ≤ f (r i) := by
  unfold Hits at q
  choose z b t using q
  exact ⟨_,mem_biUnion.mpr ⟨a,p,mem_image_of_mem _ (mem_words.mpr b)⟩,
    fun i => ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mp (t i).1,
      (Nat.le_div_iff_mul_le (by positivity)).mp (t i).2⟩⟩

theorem distinct (d : 0 < k) : 1 < need k := by
  cases k with
  | zero => omega
  | succ k => exact lt_of_le_of_lt (by omega : 1 ≤ need k + 1) (size_lt _ _)

theorem at_top (d : 0 < k) (p : Entries (need k) h M f) (q : Entries (need k) l N g)
    (x : Rising (need k) (down (nextHeight k r h) f))
    (y : Rising (need k) (down (nextHeight k s l) g)) :
    Match (need k) f g (propose k r h M) (propose k s l N) := by
  obtain ⟨a,b,c,e,i,j,v,w⟩ := paths k (p.children x) (q.children y)
  obtain ⟨z,z₀,z₁⟩ := read (p.visible x (distinct d) b) i j fun t => (v t).2.2.1
  obtain ⟨u,u₀,u₁⟩ := read (q.visible y (distinct d) e) i j fun t => (v t).2.2.2
  exact ⟨z,top k r h M z₀,u,top k s l N u₀,i,j,
    fun t => ⟨(v t).1,(v t).2.1,(z₁ t).1,(z₁ t).2,u₁ t⟩,w⟩

end
end Voronoi.RankWords
