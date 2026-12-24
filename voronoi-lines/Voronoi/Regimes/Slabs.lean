import Voronoi.Regimes.Middle

/-!
# Converting the two scalar comparisons into counts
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

theorem slabs (l : ∀ h, Slabs.LongTest p h b C) (v : ∀ h, Slabs.ShortTest p m H h b C) :
    Covers p .low ∧ Covers p .middle := by
  refine ⟨low (b:=b) (C:=C) ?_,middle (fun h => Slabs.first (l h) (v h)) ?_⟩
  · intro h S f s I b ε K₀ n eq c
    exact l h eq (Slabs.small c)
  intro h S f s I b ε K₀ n eq c
  exact l h eq (Slabs.middle c.toClock c.near)

end
end Voronoi.Regimes
