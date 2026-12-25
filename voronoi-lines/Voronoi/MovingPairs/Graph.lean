import Voronoi.MovingPairs.Weighted

/-!
# The moving pairs theorem with one exponential in the tower height
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

open Tier Towers

variable {f g : ℕ → ℕ} {n₀ m₀ n m d b : ℕ}

open Movers (meets)

theorem graph :
    ∃ C : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α]
      {A : α → Site R3} {left : α → Prop} {E : Finset (α × α)} {b : ℕ} {L R : Fin b → ℝ},
      Skew A → (∀ e ∈ E, left e.1 ∧ ¬left e.2) →
      (logStar (Fintype.card α)+2)^C ≤ b →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ R t) → (∀ ⦃t u⦄, t < u → 100*R t < L u) →
      (∀ e ∈ E, ∀ t, meets A e.1 e.2 (L t) (R t)) →
      E.card ≤ 2^((logStar (Fintype.card α)+2)^C) * Fintype.card α := by
  obtain ⟨C,p⟩ := weighted
  refine ⟨C,?_⟩
  intro α _ _ A left E b L R sk lr big pos cap gaps w
  simpa [power] using p sk lr big pos cap gaps w (fun _ => 1)

end
end Voronoi.MovingPairs
