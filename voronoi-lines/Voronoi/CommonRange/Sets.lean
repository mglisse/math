import Voronoi.CommonRange.Travel

/-!
# One common scale on exact triples or quartets
-/

namespace Voronoi.CommonRange

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}
variable {a t : Finset S.label → ℝ}

/-- Actual contact diameters and transverse widths can be supplied
independently for each exact set. -/
theorem per_pair (K : ℝ) (p : 0 < K) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ {α : Type} [Fintype α] [LinearOrder α],
      1 ≤ Fintype.card α → Fintype.card α ≤ n →
      ∀ (A : α → Site R3), Skew A → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∀ d w : Finset α → ℝ, ∀ M : Finset (Finset α),
      (∀ i ∈ M, Paths.Eligible A d w k i) →
      ∀ H : ℝ, 0 < H → (∀ i ∈ M, d i ≤ K*H ∧ H*w i ≤ d i^2) →
      M.card ≤ (support M).card * 2^((logStar n+2)^C) := by
  obtain ⟨C,c⟩ := DiameterBand.rule (Travel.between K) (between none p)
  refine ⟨C,?_⟩
  intro n α _ _ a l A sk k pk cap d w M h H pos z
  exact c n a l A sk k pk cap d w M h ⟨H,pos,z⟩

end
end Voronoi.CommonRange
