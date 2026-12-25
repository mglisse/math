import Voronoi.GainRows.Ranks

/-!
# The first rank suffices for every contact of a neighbor
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

namespace Sheets

variable (q₀ : Sheets s I name X V l E w)
include q₀

variable (g : RankRows.Setup R3 D 100 (1000*R)) (cap : Strips.steps D b ≤ n)
include g cap

/-- All the cells in a column cover any of its recorded contacts.
Apply the center comparison afresh for each choice of contact. -/
theorem near (m : x ∈ E) (v₀ : y ∈ E) (eq : V e x = V e y) (j : Fin n) (o) :
    dist (point f o (X j y)) (center s X cap x) ≤ sizeAt s X cap x := by
  let i := RankRows.pick (cells s X) cap 0 x
  have v₁ : dist (point f o (X j x)) (point f o (X j y)) ≤ (2*100+4)*(cells s X i x).radius :=
    (q₀.columns j o).centers g cap m v₀ eq 0
  change dist _ (cells s X i x).center ≤ 1000*(cells s X i x).radius
  linarith only [v₁,q₀.close i j m o,(cells s X i x).pos,
    dist_triangle_left (point f o (X j y)) (cells s X i x).center (point f o (X j x)),
    dist_comm (point f o (X j y)) (point f o (X j x)),
    dist_comm (point f o (X j x)) (cells s X i x).center]

theorem grow (m : x ∈ E) (v₀ : y ∈ E) (eq : V e x = V e y)
    {i j : Fin (b+1)} (lt : i < j) :
    1000*R*scaleAt s (visit s X cap i x) ≤ scaleAt s (visit s X cap j y) :=
  (q₀.columns (RankRows.pick (cells s X) cap 0 x) false).across g cap m v₀ eq lt

end Sheets

end
end Voronoi.GainRows
