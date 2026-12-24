import Voronoi.Regimes.Price

/-!
# The stable regime with a fixed local test
-/

namespace Voronoi.Regimes

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier
variable {C H L : ℕ}
open Charges

theorem stable (x : Tier.Rate .height 0 p.angles.labels) (l : ∀ h, Pupil.LongTest p m h b C)
    (w : ∀ h, Merger.ShortTest p m h b C) : Covers p .stable := by
  intro v t
  obtain ⟨k,y,q⟩ := Registry.ready x m
  have a := (Rate.const 2).mul y
  exact ⟨_,(a.mul (price b C m t)).mul (.const 4),
    fun h => Merger.stable (l h) (w h) q (v h) (Charges.depth h)⟩

end
end Voronoi.Regimes
