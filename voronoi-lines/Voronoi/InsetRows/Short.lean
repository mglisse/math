import Voronoi.InsetRows.Price
import Voronoi.Inset.Book
import Voronoi.GateLists.Prices
import Voronoi.Charges.Fees

/-!
# A list of normals for the angular order of the short pair
-/

namespace Voronoi.InsetRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Batch Inset
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I : Finset (Finset S.label)} {K₀ L₀ : ℕ} {zone : Batch.Zone}
variable {κ : Type} {key : Finset S.label → κ}

theorem short (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) :
    ∃ u, Tier.Rate .height 1 u ∧
      ∀ {S : Sample R3 (some d)} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
        {zone K₀ n} {key : Finset S.label → Key s}, Listed s I zone K₀ n →
        Book s I key K₀ → Condense.Prepared f I (row f key) (K₀*u (levels S.n)) := by
  obtain ⟨u,g,a⟩ := paid cfg pc
  obtain ⟨v,t,b⟩ := GateLists.prices (some d)
  refine ⟨_,(Rate.const 8).mul (Charges.short (g.add t)),?_⟩
  intro S f s I zone K₀ n key c r
  exact prepared r c (a _ _ (Nat.le_add_right ..)) rfl (b _ _ (Nat.le_add_left ..))

end
end Voronoi.InsetRows
