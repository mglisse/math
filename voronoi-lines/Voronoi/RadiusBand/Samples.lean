import Voronoi.RadiusBand.Height

/-!
# One band in arbitrary units
-/

namespace Voronoi.RadiusBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R : ℝ}

theorem marks (χ : Option ℕ) :
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 χ, band S →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  cases χ with
  | none =>
    obtain ⟨f,p,c⟩ := LongCore.marks 0
    exact ⟨f,p,fun S h => c (recorded S) h⟩
  | some d => exact LongCore.marks d

theorem samples (χ : Option ℕ) :
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ S : Sample R3 χ, ∀ {R : ℝ}, 0 < R →
      (∀ i ∈ S.M, S.r i ∈ Set.Icc R (2*R)) →
      S.M.card ≤ (support S.M).card * f (levels S.n) := by
  obtain ⟨f,p,c⟩ := marks χ
  refine ⟨f,p,?_⟩
  intro S R r h
  apply c (S.scaled r)
  intro i hi
  rw [S.scaled_r]
  exact ⟨(one_le_div r).mpr (h i hi).1,(div_le_iff₀ r).mpr (h i hi).2⟩

end
end Voronoi.RadiusBand
