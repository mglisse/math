import Voronoi.ShortCore.Plan

/-!
# A single exponential under the short chord condition alone
-/

namespace Voronoi.ShortCore

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable Compression ForwardFeet PlaneCopies Tier Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}
variable {c₀ σ ξ : ℝ} {a₁ a₂ : Bool} {B : R3}
variable {M B₀ B₁ : ℕ} {u₀ v₀ : ℕ → ℕ}

theorem graph :
    ∃ η G : ℝ, 0 < η ∧ 2 ≤ G ∧ ∀ d : ℕ, ∃ C : ℕ,
    ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z] {V : Bool → Z → β} {E : Finset Z}
      {L n h : ℕ} {K : ℝ} {T : Table S Z n}, Sized S Z h → G ≤ K →
      (logStar h+2)^C ≤ n → Valid T V E L K →
      (∀ e ∈ E, ∀ i, T.D e ≤ η*T.t e i false) →
      ThinAt V E ((L+1)^2 * 2^((logStar h+2)^C)) := by
  obtain ⟨η,G,w⟩ := plans
  obtain ⟨p⟩ := w 0
  refine ⟨η,G,p.step,p.grow,?_⟩
  intro d
  obtain ⟨P⟩ := w d
  obtain ⟨C,c⟩ := MovingPairs.together P.poly P.single
  refine ⟨C,?_⟩
  intro S Z β _ V E L n h K T size high many q short
  exact Log.Cut.Overlap.Thin.mono (P.test size high ((c h).1.trans many) q short)
    (Nat.mul_le_mul_left _ (c h).2)

end
end Voronoi.ShortCore
