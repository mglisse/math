import Voronoi.Synchrony.Graph

/-!
# Agreeing on several coordinates with one block of steps
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

variable [Fintype ι] {F : α → α → Prop} {V : Finset α}

def fees (k b h : ℕ) := price b h ^ k

theorem fees_slow (k b : ℕ) : Short.Slow (fees k b) := (slow b).pow k

theorem together [DecidableEq α] (p : ι → Local F (5*b) h)
    (test : ∀ (T : Edges F → Prop), (∀ a, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      (p a).hi (slot i 0) e < (p a).lo (slot j 0) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (fees (Fintype.card ι) b h * D) := by
  let W (x : α) (a : ι) := words b ((p a).common x)
  let valid (w : ι → Fin b → ℕ) (g : Edges F) := ∀ a, (p a).follows (w a) g
  refine Sparse.collect (fun x => Fintype.piFinset (W x))
    (fun w x y => ∃ g : F x y, valid w ⟨(x,y),g⟩) ?_ ?_ ?_
  · intro x
    rw [Fintype.card_piFinset,fees,← card_univ,← prod_const]
    apply prod_le_prod'
    intro a _
    unfold W
    rw [words_size]
    exact Nat.pow_le_pow_left ((p a).cost x) b
  · intro x y g
    choose w u v f using fun (a : ι) (i : Fin b) => (p a).block ⟨(x,y),g⟩ i
    exact ⟨w,Fintype.mem_piFinset.mpr (fun a => mem_words.mpr (u a)),
      Fintype.mem_piFinset.mpr (fun a => mem_words.mpr (v a)),g,f⟩
  intro w
  exact test (valid w) (fun a _ _ lt _ _ e f => (p a).ordered (e a) (f a) lt)

end
end Voronoi.Synchrony
