import Voronoi.Loans.Strict

/-!
# At most thirty-six exceptional times per stored position on average
-/

namespace Voronoi.Loans

open Finset Branches Depths
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ] [Fintype γ]
variable {A V U : Finset γ} {j : γ → ℤ} {F n : ℕ} {a b c d r f g : γ → γ}
variable {v w x y u : γ} {G : ℤ}

/-- A bound for the number of times at which the last intermediate
cell and the time cell have different descendant records.
One observation at each such time suffices. -/
theorem exceptions (τ : Tree γ F) (z : StrictAnti j)
    (l : Jump V r a b) (q : Jump V r b c) (p : Jump V r c d)
    (s : ∀ v ∈ V, r v ∈ A)
    (t : ∀ v ∈ V, ∃ i : ℕ, Gaps j (2^i) a b c d v)
    (ex : ∀ v ∈ V, trace A (d v) ≠ trace A v) :
    V.card ≤ 36 * A.card := by
  let P := fun v => trace A (a v) = trace A (b v)
  let Q := fun v => trace A (c v) = trace A (d v)
  have f₁ : ∀ v ∈ V, trace A (a v) ≠ trace A v := by
    intro v h eq
    have chain := (p.mid v h).trans ((q.mid v h).trans (l.mid v h))
    exact ex v h (Subset.antisymm (shrink A (p.high v h))
      (eq.symm.subset.trans (shrink A chain)))
  have f₂ : ∀ v ∈ V, trace A (c v) ≠ trace A v := by
    intro v h eq
    exact ex v h (Subset.antisymm (shrink A (p.high v h))
      (eq.symm.subset.trans (shrink A (p.mid v h))))
  have m₁ : (V.filter P).card ≤ 2*A.card := l.count τ s f₁
  have m₂ : (V.filter Q).card ≤ 2*A.card := p.count τ s f₂
  let U := V.filter (¬ P ·)
  let W := U.filter (¬ Q ·)
  have sub : W ⊆ V := (filter_subset _ U).trans (filter_subset _ V)
  have m₃ : W.card ≤ 32 * A.card :=
    many τ z (l.restrict sub) (q.restrict sub) (p.restrict sub)
      (fun v i => s v (sub i)) (fun v i => t v (sub i))
      (fun _ i => (mem_filter.mp (mem_filter.mp i).1).2) (fun _ i => (mem_filter.mp i).2)
  have m₄ : (U.filter Q).card ≤ (V.filter Q).card :=
    card_le_card (filter_subset_filter Q (filter_subset _ V))
  have a₁ : (V.filter P).card + U.card = V.card := card_filter_add_card_filter_not _
  have a₂ : (U.filter Q).card + W.card = U.card := card_filter_add_card_filter_not _
  omega

/-- The levels come from rounding the logarithms of intermediate
lengths down in a spatial tree. -/
theorem increments {p q : ℝ} {a b c d v G : ℤ} (h : 0 < G)
    (l : 2*G ≤ q) (u : q < 4*G)
    (a₀ : p+q/10 < (a:ℝ)+1) (b₀ : (b:ℝ) ≤ p+2*q)
    (c₀ : p+6*q < (c:ℝ)+1) (d₀ : (d:ℝ) ≤ p+16*q)
    (v₀ : p+100*q < (v:ℝ)+1) :
    b + 2 * G ≤ c ∧ d ≤ a + 103 * G ∧ b + 120 * G ≤ v := by
  have h' : (1:ℝ) ≤ G := by exact_mod_cast h
  have x : (b:ℝ)+2*G ≤ c := by linarith
  have y : (d:ℝ) ≤ a + 103*G := by linarith
  have z : (b:ℝ)+120*G ≤ v := by linarith
  exact ⟨by exact_mod_cast x,by exact_mod_cast y,by exact_mod_cast z⟩

end
end Voronoi.Loans
