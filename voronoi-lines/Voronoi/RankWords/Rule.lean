import Voronoi.RankWords.Descent

/-!
# A linear rule for locally ordered observations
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

def Rule (k L C Z : ℕ) :=
  ∃ Q : ℕ → Finset (Word k),
    (∀ M, (Q M).card ≤ C*M) ∧
    ∀ ⦃M N : ℕ⦄ ⦃f g : ℕ → ℕ⦄, M ≤ Z → N ≤ Z → Rising L f → Rising L g →
      (∀ i < L, f i < M) → (∀ i < L, g i < N) → Match L f g (Q M) (Q N)

theorem local_rule (d : 0 < k) (p : h ≤ Towers.tower r) :
    Rule k (amount k r) (price k r) (2^h) :=
  ⟨propose k r h,affordable k p,fun _ _ _ _ u v => agree d r u v⟩

theorem simultaneous (d : 0 < k) (N : ℕ) :
    Rule k (amount k (Towers.logStar N)) (price k (Towers.logStar N)) N := by
  obtain ⟨Q,w,c⟩ := local_rule d (Towers.ceil N)
  have e := (Nat.lt_two_pow_self (n:=N)).le
  exact ⟨Q,w,fun _ _ _ _ u v => c (u.trans e) (v.trans e)⟩

theorem amount_pos (k r : ℕ) : 0 < amount k r :=
  pow_pos (need_pos k) _

end
end Voronoi.RankWords
