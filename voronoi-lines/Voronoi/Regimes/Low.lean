import Voronoi.Registry.Ready
import Voronoi.Slabs.Listed

/-!
# The low regime with a fixed local test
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

def Covers (p : Plot.Parameters χ) (o : Batch.Zone) :=
  ∀ u, Tier.Rate .height 2 u → ∃ v, Tier.Rate .height 2 v ∧ ∀ h, Batch.Goal p o h (u h) (v h)

theorem low (l : ∀ h, Encounter.Low p h b C) : Covers p .low := by
  intro v t
  exact ⟨_,(tape b (.const C) t).mul (.const Scalar.colors),
    fun h => Encounter.low (l h) (v h) (Charges.depth h)⟩

end
end Voronoi.Regimes
