import Voronoi.RankWords.Chunks

/-!
# Keeping the first positions or descending in one list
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

def Win (k m r s : ℕ) :=
  ∀ ⦃h l M N : ℕ⦄ ⦃f g : ℕ → ℕ⦄, Entries m h M f → Entries m l N g →
    Match m f g (propose k r h M) (propose k s l N)

theorem Win.swap (d : Win k m r s) : Win k m s r :=
  fun _ _ _ _ _ _ a b => (d b a).swap

theorem visible (d : 0 < k) (p : 0 < m)
    (u : ∀ r', r = r'+1 → Win k m r' s) (v : ∀ s', s = s'+1 → Win k m r s') :
    Win k (m*need k) r s := by
  intro h l M N f g a b
  by_cases left : Rising (need k) (down (nextHeight k r h) (fun i => f (pick m i)))
  case neg =>
    obtain ⟨r',e,x,w,q,c⟩ := hidden a p left
    exact (u _ e c (b.sub w q)).lift w q (by rw [e]; exact rest ..) Subset.rfl
  by_cases right : Rising (need k) (down (nextHeight k s l) (fun i => g (pick m i)))
  case neg =>
    obtain ⟨s',e,x,w,q,c⟩ := hidden b p right
    exact (v _ e (a.sub w q) c).lift w q Subset.rfl (by rw [e]; exact rest ..)
  have w := pick_rise p (need k)
  have q := pick_bound p (n:=need k)
  exact (at_top d (a.sub w q) (b.sub w q) left right).lift w q Subset.rfl Subset.rfl

end
end Voronoi.RankWords
