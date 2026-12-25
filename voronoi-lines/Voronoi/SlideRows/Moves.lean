import Voronoi.SlideRows.Data

/-!
# Radial motion for both ends of each long pair
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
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
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

theorem moves (p : Setup G ε) (a : Seen T V E 1)
    (steps : NodeRings.Steps V E Y r₁ G)
    (size : ∀ z ∈ E, ∀ i o, r₁ i z ≤ dist (contact T i z o) (Y z) ∧
      dist (contact T i z o) (Y z) ≤ 10^23*r₁ i z) :
    RadialMoves.Moves T V E 1 Y ε := by
  refine ⟨a,?_,?_⟩
  · intro z m i o
    rw [RadialMoves.step,RadialMoves.jump,←dist_eq_norm]
    exact (steps.positive z m i).trans_le (size z m i o).1
  intro a x u y v h i j lt o t
  rw [←dist_eq_norm,RadialMoves.step,RadialMoves.jump,←dist_eq_norm]
  exact transfer p ((dist_triangle (contact T i x o) (Y x) (Y y)).trans
    (add_le_add (size x u i o).2 le_rfl)) (size y v j t).1
    (by rw [dist_comm]; exact steps.close a y v x u h.symm j)
    (steps.later a x u y v h i j lt) (steps.positive y v j).le

end
end Voronoi.SlideRows
