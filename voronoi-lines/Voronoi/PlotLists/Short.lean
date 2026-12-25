import Voronoi.PlotLists.Brief

/-!
# A list for the short pair from either starting node
-/

namespace Voronoi.PlotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}

theorem short (a₀ : TrailCost.Available d F 2 δ a) (pc : p.c ≤ δ)
    (path : Climb.Path s r D₁) (g : ∀ i ∈ S.M, u i ≤ r i)
    (tree : Branches.Tree s.Cell F) (ord : Branches.Walks w w')
    (low : a (levels S.n) ≤ N) : CellLists.Provides S.M u s.bottom f.R.short w w' N := by
  obtain ⟨B,h⟩ := Powers.prepare p.units f.group (Tilted.plan f.data.routes)
  exact a₀.get pc h (TrailRows.short_returns (D₁:=D₁) (o₀:=sign s) f.measured s.signed.caps)
    (fun _ m => (g _ m).trans (path.low _ m)) (fun _ _ => le_rfl)
    (fun _ m => ⟨brief path m,entry s m,upper path (g _ m) m⟩) tree ord low

end
end Voronoi.PlotLists
