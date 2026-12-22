import Voronoi.Synchrony.Intervals

/-!
# Weak real comparisons, with ties broken by the step
-/

namespace Voronoi.Synchrony

open Finset Repetition Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b c d e i j k l m n p q r s t h K D M : ℕ}
variable {A B : Finset ℕ}

variable [Fintype α] [Fintype ι] {F : α → α → Prop} {V : Finset α}

def line (t : ℝ) (i : Fin m) : Lex (ℝ × ℕ) := toLex (t,i.val)

theorem line_lt {s t : ℝ} {i j : Fin m} (a : s ≤ t) (v : i < j) : line s i < line t j :=
  Prod.Lex.lt_iff.mpr (a.lt_or_eq.imp_right (fun g => ⟨g,v⟩))

theorem line_le {s t : ℝ} {i j : Fin m} (p : line s i < line t j) : s ≤ t :=
  (Prod.Lex.lt_iff.mp p).elim (fun t => le_of_lt t) (fun u => u.1.le)

theorem weak [DecidableEq α] (a : Fintype.card α ≤ 2^h)
    (lo hi : ι → Fin (5*b) → Edges F → ℝ)
    (ok : ∀ u i e, lo u i e ≤ hi u i e)
    (apart : ∀ u, ∀ ⦃i j⦄, i < j → ∀ ⦃x e f⦄, touches x e → touches x f → hi u i e ≤ lo u j f)
    (test : ∀ (T : Edges F → Prop), (∀ u, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      hi u (slot i 0) e ≤ lo u (slot j 0) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (loss (Fintype.card ι) b h * D) := by
  let p : ι → Windows F (Lex (ℝ × ℕ)) (5*b) := fun u =>
    ⟨fun i e => line (lo u i e) i,fun i e => line (hi u i e) i,fun i e => by
      rcases (ok u i e).lt_or_eq with v|v
      · exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl v))
      exact (congrArg (fun t => line t i) v).le,fun _ _ lt _ _ _ l r => line_lt (apart u lt l r) lt⟩
  apply intervals a p
  intro T x
  exact test T (fun u _ _ t _ _ l r => line_le (x u t l r))

end
end Voronoi.Synchrony
