import Voronoi.Registry.Paid
import Voronoi.Inset.Book

/-!
# Normal directions on the short pair
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Plot Batch Inset

theorem short (b : Tier.Rate .height 0 p.angles.labels) :
    ∃ u, Tier.Rate .height 2 u ∧
      ∀ {S : Sample R3 χ} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
        {zone K₀ n} {key : Finset S.label → Key s}, Listed s I zone K₀ n →
        Book s I key K₀ → Condense.Prepared f I (row f key) (K₀*u (levels S.n)) := by
  obtain ⟨u,g,a⟩ := (paid p b).and (Span.prices (μ:=.height) (χ:=χ))
  refine ⟨_,(Rate.const 8).mul (Charges.short g),?_⟩
  intro S f s I zone K₀ n key c r
  obtain ⟨z,t⟩ := a (levels S.n) _ le_rfl
  exact r.prepared c z rfl t

end
end Voronoi.Registry
