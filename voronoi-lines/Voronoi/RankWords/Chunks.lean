import Voronoi.RankWords.Read

/-!
# Testing the first positions of successive pieces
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

def pick (m i : ℕ) := m*i

theorem pick_rise (p : 0 < m) (n : ℕ) : Rising n (pick m) :=
  fun _ _ t _ => Nat.mul_lt_mul_of_pos_left t p

theorem pick_bound (p : 0 < m) : ∀ i < n, pick m i < m*n :=
  fun _ t => Nat.mul_lt_mul_of_pos_left t p

theorem hidden (e : Entries (m*n) h M f) (p : 0 < m)
    (miss : ¬Rising n (down (nextHeight k r h) (fun i => f (pick m i)))) :
    ∃ r', r = r'+1 ∧ ∃ x, Rising m x ∧ (∀ i < m, x i < m*n) ∧
      Entries m (lower k h) M (fun i => f (x i)) := by
  cases r with
  | zero =>
    have w := (e.sub (pick_rise p n) (pick_bound p)).rise
    simp only [Rising,down,nextHeight,if_true,pow_zero,Nat.div_one] at miss
    exact (miss w).elim
  | succ r =>
    change ¬ Rising n (down (lower k h) (fun i => f (pick m i))) at miss
    unfold Rising down at miss
    push Not at miss
    obtain ⟨i,j,t,w,v⟩ := miss
    let x := fun a => m*i+a
    have d : Rising m x := fun _ _ t _ => Nat.add_lt_add_left t _
    have hi (a) (l : a < m) : x a < pick m j := by
      have u := Nat.mul_le_mul_left m t
      rw [Nat.mul_succ] at u
      unfold x pick
      omega
    have q : ∀ a < m, x a < m*n := fun a l => (hi a l).trans (pick_bound p _ w)
    refine ⟨r,rfl,x,d,q,⟨⟨(e.sub d q).rise,?_⟩,(e.sub d q).valid⟩⟩
    intro a b l u
    dsimp only
    refine le_antisymm (Nat.div_le_div_right (e.rise _ _ (d _ _ l u) (q b u)).le) ?_
    have a₀ : f (pick m i) ≤ f (x a) :=
      Spines.compare e.rise (Nat.le_add_right _ _) (q _ (l.trans u))
    have b₀ := e.rise _ _ (hi b u) (pick_bound p _ w)
    exact (Nat.div_le_div_right b₀.le).trans (v.trans (Nat.div_le_div_right a₀))

end
end Voronoi.RankWords
