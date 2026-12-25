import Voronoi.RankWords.Children

/-!
# Induction on the total number of descents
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

theorem winner (d : 0 < k) (t : r+s = n) :
    Win k (need k ^ (n+1)) r s := by
  induction n generalizing r s with
  | zero =>
    rw [pow_one]
    simpa only [one_mul] using visible d (Nat.succ_pos 0) (m:=1) (r:=r) (s:=s)
      (by intros; omega) (by intros; omega)
  | succ n ih =>
    rw [pow_succ]
    exact visible d (pow_pos (need_pos k) _)
      (fun r' e => ih (r:=r') (s:=s) (by omega))
      (fun s' e => ih (r:=r) (s:=s') (by omega))

def amount (k r : ℕ) := need k ^ (r+r+1)
def price (k r : ℕ) := 2*3^k*(Pricing.scale k ^ k + r)

theorem agree (d : 0 < k) (r : ℕ) (u : M ≤ 2^h) (v : N ≤ 2^h)
    (a : Rising (amount k r) f) (b : Rising (amount k r) g)
    (x : ∀ i < amount k r, f i < M) (y : ∀ i < amount k r, g i < N) :
    Match (amount k r) f g (propose k r h M) (propose k r h N) :=
  winner d (r:=r) (s:=r) rfl (Entries.initial a x u) (Entries.initial b y v)

theorem affordable (k : ℕ) (p : h ≤ Towers.tower r) (N : ℕ) :
    (propose k r h N).card ≤ price k r*N := by
  have a : 1 ≤ Pricing.scale k := by unfold Pricing.scale; exact pow_pos (by omega : 0 < 2*k+10) 2
  have w := p.trans (Nat.le_mul_of_pos_left (Towers.tower r) a)
  exact (cost ..).trans (Nat.mul_le_mul_right N
    (Nat.mul_le_mul_left _ (Pricing.rank_bill w)))

end
end Voronoi.RankWords
