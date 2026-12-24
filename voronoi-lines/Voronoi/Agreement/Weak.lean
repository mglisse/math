import Voronoi.Synchrony.Weak
import Voronoi.Agreement.Growth

/-!
# Weak real comparisons at arbitrary logarithmic depth

Break ties by the row index before using the interval theorem.
-/

namespace Voronoi.Agreement

open Finset Synchrony Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β ι : Type} {a b k n q r t h D : ℕ}
variable [Fintype α] [Fintype ι] {F : α → α → Prop} {V : Finset α}

theorem weak [DecidableEq α] (a : Fintype.card α ≤ 2^h)
    (lo hi : ι → Fin (need r b) → Edges F → ℝ)
    (ok : ∀ u i e, lo u i e ≤ hi u i e)
    (apart : ∀ u, ∀ ⦃i j⦄, i < j → ∀ ⦃x e f⦄, touches x e → touches x f → hi u i e ≤ lo u j f)
    (test : ∀ (T : Edges F → Prop), (∀ u, ∀ ⦃i j : Fin b⦄, i < j → ∀ ⦃e f⦄, T e → T f →
      hi u (kept r i) e ≤ lo u (kept r j) f) →
      Sparse V (fun x y => ∃ a : F x y, T ⟨(x,y),a⟩) q D) :
    Sparse V F q (fees (Fintype.card ι) r b h * D) := by
  let p : ι → Windows F (Lex (ℝ × ℕ)) (need r b) := fun u =>
    ⟨fun i e => line (lo u i e) i,fun i e => line (hi u i e) i,fun i e => by
      rcases (ok u i e).lt_or_eq with v|v
      · exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl v))
      exact (congrArg (fun t => line t i) v).le,fun _ _ lt _ _ _ l r => line_lt (apart u lt l r) lt⟩
  apply intervals a p
  intro T x
  exact test T (fun u _ _ t _ _ l r => line_le (x u t l r))

end
end Voronoi.Agreement
