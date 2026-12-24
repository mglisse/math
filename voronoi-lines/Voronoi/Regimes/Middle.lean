import Voronoi.Regimes.Low

/-!
# The middle regime with a fixed local test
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

theorem middle (x : ∀ h, Encounter.First p m h b C L) (y : ∀ h, Encounter.Second p m h b C) :
    Covers p .middle := by
  intro v t
  have g := tape b (.const C) t
  have r := (Rate.const 1).add (g.mul (.const L))
  exact ⟨_,((r.mul g).mul (.const (Notches.colors m))).mul (.const Scalar.colors),
    fun h => Encounter.mid (x h) (y h) (v h) (Charges.depth h)⟩

end
end Voronoi.Regimes
