import Voronoi.ShortRows.Samples
import Voronoi.Guard.Affine

/-!
# Mixing triples and quartets on the same pair budget
-/

namespace Voronoi.ShortRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {χ : Option ℕ}

theorem samples (χ : Option ℕ) (pk : 1 ≤ K) :
    Guard.Bound (χ:=χ) (Soft.Eligible K) (Rate .height 1) := by
  cases χ with
  | none =>
    obtain ⟨f,v,c⟩ := exposed 0 pk
    exact ⟨f,v,fun S h => c (ContactOrder.recorded S) h⟩
  | some d => exact exposed d pk

theorem mix {α : Type} {W : Finset (Finset α)} {N : ℕ}
    (size : ∀ i ∈ W, i.card = 3 ∨ i.card = 4)
    (test : ∀ k, 1 ≤ k → k ≤ 2 → ∀ A ⊆ W, (∀ i ∈ A, i.card = k+2) → A.card ≤ N) :
    W.card ≤ 2*N := by
  have t : (W.card:ℝ) ≤ 2*(N:ℝ) := by
    refine ContactOrder.mix (p:=fun k I => I.card = k+2) size (fun _ _ _ a => a) ?_
    intro k pk u A l a
    exact_mod_cast test k pk u A l a
  exact_mod_cast t

theorem twice (n j : ℕ) : 2*2^((n+2)^j) ≤ 2^((n+2)^(j+1)) := by
  rw [mul_comm,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ]
  have u : 0 < (n+2)^j := by positivity
  nlinarith

end
end Voronoi.ShortRows
