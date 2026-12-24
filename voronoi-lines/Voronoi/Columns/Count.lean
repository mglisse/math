import Voronoi.Columns.Parameters

/-!
# The two-column lemma with arbitrary ordered parameter values
-/

namespace Voronoi.Columns

open Finset
open scoped Classical
noncomputable section

variable {α : Type} {S T : Finset α} {F G : ℕ → Finset α}
variable {a c : α} {m n h i j k l b r s t u v p q x y d A B : ℕ}

open Agreement
variable {β : Type} [LinearOrder β] {T : Finset β} {f g : β → α} {w : ℕ → ℕ}

theorem Allowance.count (o : Allowance s B w) (e : S.card ≤ n)
    (u : Column s T S f) (v : Column s T S g)
    (p : ∀ a ∈ S, ∀ c ∈ S, ∃ D : Finset β, D.card ≤ B ∧
      ∀ i ∈ T, f i = a → g i = c → i ∈ D) :
    T.card ≤ S.card*w n := by
  rcases T.eq_empty_or_nonempty with z|l
  · simp [z]
  obtain ⟨z,t⟩ := listing l
  exact o n S e T.card _ _ (u.word t) (v.word t) (t.few p u v)

theorem count (s B r : ℕ) :
    ∃ w, Bound r w ∧
    ∀ n : ℕ, ∀ ⦃α β : Type⦄ [LinearOrder β] (T : Finset β) (S : Finset α),
      S.card ≤ n → ∀ f g : β → α, Column s T S f → Column s T S g →
      (∀ a ∈ S, ∀ c ∈ S, ∃ D : Finset β, D.card ≤ B ∧
         ∀ i ∈ T, f i = a → g i = c → i ∈ D) →
      T.card ≤ S.card*w n := by
  obtain ⟨w,u,v⟩ := table s B r
  exact ⟨w,u,fun _ {_ _} [_] _ _ e _ _ p q l => v.count e p q l⟩

end
end Voronoi.Columns
