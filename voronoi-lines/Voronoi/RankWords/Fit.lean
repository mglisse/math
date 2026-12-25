import Voronoi.RankWords.Lists

/-!
# The two words choose cuts in matching windows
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

def Fits (n : ℕ) (f g : ℕ → ℕ) (z w : Word k) :=
  ∃ x y : Fin k → ℕ,
    (∀ i, x i < y i ∧ y i < n ∧ f (x i) < z i ∧ z i ≤ f (y i) ∧
      g (x i) < w i ∧ w i ≤ g (y i)) ∧ ∀ i j, i < j → y i < x j

def Match (n : ℕ) (f g : ℕ → ℕ) (A B : Finset (Word k)) :=
  ∃ z ∈ A, ∃ w ∈ B, Fits n f g z w

theorem Match.lift (t : Match m (fun i => f (x i)) (fun i => g (x i)) A B)
    (r : Rising m x) (q : ∀ i < m, x i < n) (p : A ⊆ C) (s : B ⊆ D) :
    Match n f g C D := by
  obtain ⟨z,a,w,b,l,u,e,c⟩ := t
  refine ⟨z,p a,w,s b,fun i => x (l i),fun i => x (u i),?_,?_⟩
  · intro i
    exact ⟨r _ _ (e i).1 (e i).2.1,q _ (e i).2.1,(e i).2.2⟩
  exact fun i j h => r _ _ (c i j h) ((e j).1.trans (e j).2.1)

theorem Match.swap (t : Match n f g A B) : Match n g f B A := by
  obtain ⟨z,a,w,b,l,u,e,c⟩ := t
  refine ⟨w,b,z,a,l,u,?_,c⟩
  intro i
  obtain ⟨r,p,v₁,v₂,v₃,v₄⟩ := e i
  exact ⟨r,p,v₃,v₄,v₁,v₂⟩

end
end Voronoi.RankWords
