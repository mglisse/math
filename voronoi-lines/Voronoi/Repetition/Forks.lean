import Voronoi.Repetition.Cells

/-!
# Branching events in a binary tree
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/-- Both children contain at least k times from S. -/
def Fork (T S : Finset ι) (k : ℕ) (v : List Bool) :=
  ∀ a : Bool, k ≤ pop T S (a :: v)

theorem fork_iff : Fork T S k v ↔
    k ≤ pop T S (false :: v) ∧ k ≤ pop T S (true :: v) :=
  ⟨fun g => ⟨g _,g _⟩,fun ⟨f,t⟩ a => by cases a <;> assumption⟩

theorem Fork.less (g : Fork T S k v) (p : i ≤ k) : Fork T S i v :=
  fun a => p.trans (g a)

theorem Fork.size (g : Fork T S k v) : 2*k ≤ pop T S v := by
  obtain ⟨f,t⟩ := fork_iff.mp g
  rw [pop_add]
  omega

theorem Fork.events (g : Fork T S 2 v) (p : Separated S U) (s : U ⊆ T) :
    Fork T U 1 v :=
  fun a => pop_event p s (g a)

/-- Sum a zero-one charge over the nodes strictly above the last level. -/
def tally (h : ℕ) (v : List Bool) (R : List Bool → Prop) :=
  ((tree h v).filter R).card

theorem tally_sum (h : ℕ) (v : List Bool) (R : List Bool → Prop) :
    tally h v R = ∑ w ∈ tree h v, if R w then 1 else 0 := by
  rw [tally,← sum_filter]
  simp

@[simp] theorem tally_zero (v : List Bool) (R : List Bool → Prop) : tally 0 v R = 0 := by
  simp [tally,tree]

theorem tally_add (h : ℕ) (v : List Bool) (R : List Bool → Prop) :
    tally (h+1) v R = (if R v then 1 else 0) +
      (tally h (false :: v) R + tally h (true :: v) R) := by
  simp only [tally_sum,sum_tree]

theorem tally_mono {R Q : List Bool → Prop} (p : ∀ w ∈ tree h v, R w → Q w) :
    tally h v R ≤ tally h v Q :=
  card_le_card (fun w m => mem_filter.mpr ⟨(mem_filter.mp m).1,
    p w (mem_filter.mp m).1 (mem_filter.mp m).2⟩)

/-- Each k-fold branching consumes k units of the excess above k. -/
theorem fork_excess (T S : Finset ι) (k h : ℕ) (v : List Bool) :
    k * tally h v (Fork T S k) ≤ pop T S v - k := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    have u := ih (false :: v)
    have w := ih (true :: v)
    rw [tally_add,mul_add,mul_add,pop_add]
    split_ifs with g
    · obtain ⟨f,t⟩ := fork_iff.mp g
      rw [mul_one]
      omega
    · rw [mul_zero]
      omega

theorem forks_le (s : S ⊆ T) (k h : ℕ) :
    k * tally h [] (Fork T S k) ≤ S.card := by
  have g := fork_excess T S k h []
  rw [pop_root s] at g
  omega

theorem branching (s : S ⊆ T) (h : ℕ) :
    tally h [] (Fork T S 1) ≤ S.card := by simpa using forks_le s 1 h

theorem fork_exact (p : T.card ≤ 2^h) (v : List Bool) (u : v.length+n = h) :
    tally n v (Fork T S 1) = pop T S v - 1 := by
  induction n generalizing v with
  | zero =>
    have g := (card_le_card (inter_subset_left (s₁:=cell T v) (s₂:=S))).trans (cell_sizes p v)
    rw [show h - v.length = 0 by omega,pow_zero] at g
    rw [tally_zero,pop]
    omega
  | succ n ih =>
    rw [tally_add,ih _ (by simp; omega),ih _ (by simp; omega),pop_add T S v]
    simp only [fork_iff]
    split <;> omega

theorem splits_le (s : S ⊆ T) (p : T.card ≤ 2^h) :
    S.card ≤ 1 + tally h [] (Fork T S 1) := by
  rw [fork_exact p [] (by simp),pop_root s]
  omega

end
end Voronoi.Repetition
