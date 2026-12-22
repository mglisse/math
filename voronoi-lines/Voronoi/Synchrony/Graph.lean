import Voronoi.Synchrony.Blocks
import Voronoi.Repetition.Bills
import Voronoi.Short.Slow

/-!
# From comparisons at each label to intervals common to the whole graph
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

variable {F : α → α → Prop} {V : Finset α}

def price (b h : ℕ) := charge (5*b) h ^ b

theorem slow (b : ℕ) : Short.Slow (price b) :=
  ((Short.Slow.const (5*b)).mul
    (((Short.Slow.log.add (.const 1)).add (.const 1)).mul (.const 6))).pow b

namespace Local
variable (p : Local F (5*b) h)

/-- All edges which use the indicated cut at the end of every block. -/
def follows (w : Fin b → ℕ) (g : Edges F) :=
  ∀ i, p.hi (slot i 0) g < w i ∧ w i ≤ p.hi (slot i 4) g

def group (w : Fin b → ℕ) (x y : α) := ∃ g : F x y, p.follows w ⟨(x,y),g⟩

theorem ordered {w : Fin b → ℕ} {e f : Edges F} (a : p.follows w e) (l : p.follows w f)
    {i j : Fin b} (d : i < j) : p.hi (slot i 0) e < p.lo (slot j 0) f :=
  (a i).1.trans_le ((l i).2.trans (p.apart (between d _ _) (x:=f.val.1) (.inl rfl) (.inl rfl)).le)

theorem graph [DecidableEq α]
    (test : ∀ (T : Edges F → Prop), (∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      p.hi (slot i 0) e < p.lo (slot j 0) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (price b h * D) := by
  refine Sparse.collect (fun x => words b (p.common x)) p.group ?_ ?_ ?_
  · intro x
    rw [words_size]
    exact Nat.pow_le_pow_left (p.cost x) b
  · intro x y g
    choose w u v f using p.block ⟨(x,y),g⟩
    exact ⟨w,mem_words.mpr u,mem_words.mpr v,g,f⟩
  intro w
  exact test (p.follows w) (fun _ _ lt _ _ e f => p.ordered e f lt)

end Local

end
end Voronoi.Synchrony



