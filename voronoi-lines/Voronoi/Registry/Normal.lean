import Voronoi.Registry.Separated
import Voronoi.Condense.Lists

/-!
# Normal directions on the two long pairs
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Plot Batch Beacon Glint Condense

theorem normal (χ : Option ℕ) :
    ∃ u, Tier.Rate .height 2 u ∧
      ∀ {S : Sample R3 χ} {p : Plot.Parameters χ} {f : Model S p} {s : Scene f}
        {I : Finset (Finset S.label)} {zone K₀ n},
      Listed s I zone K₀ n → ∀ e, Prepared f I (long s e) (K₀*u (levels S.n)) := by
  obtain ⟨u,b,w⟩ := separated χ
  exact ⟨_,(Tier.Rate.const 4).mul b,
    fun {S} _ _ _ _ _ _ _ z e => prepared (w (levels S.n) _ le_rfl) rfl z e⟩

end
end Voronoi.Registry
