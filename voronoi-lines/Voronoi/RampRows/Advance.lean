import Voronoi.BranchRows.Sample
import Voronoi.PairLists.Initial
import Voronoi.Ramp.Stretch
import Voronoi.PlotLists.Initial

/-!
# Advancing the diameter along the same long pair
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}

variable (g : BranchRows.Rows S.M s.coarse s.leaf (f.R.long e)
    (PairLists.Below s.coarse s.leaf) X V l E)
include g

theorem advance (m₀ : z ∈ E) (lt : i₀ < i₁) :
    (s.coarse (X i₀ z)).radius < S.d (X i₁ z) ∧
    Tilted.start f.t (X i₀ z) ≤ S.d (X i₁ z) := by
  have v : (s.coarse (X i₀ z)).radius < (s.coarse (X i₁ z)).radius :=
    s.net.f.strict (Node.ht (g.along m₀ lt))
  rw [s.basic (g.mem i₀ z m₀),s.basic (g.mem i₁ z m₀),Ticks.lt] at v
  have h := g.mem i₀ z m₀
  have u := g.mem i₁ z m₀
  have c := Ramp.jump h u ((g.label i₀ z m₀).trans (g.label i₁ z m₀).symm)
    v (g.below i₀ i₁ z m₀)
  have r := Ramp.scale_gap f h u s.offset c
  have b := Model.middle u
  have pd := S.positive_d _ u
  constructor
  · rw [s.basic h]
    apply lt_of_lt_of_le _ (Ticks.lower pd)
    apply Ticks.strict
    change f.coarse s.offset (X i₀ z) < Model.diam (S:=S) (X i₁ z)
    omega
  have d : (10:ℝ)^25 ≤ Ticks.pow16 100 := by norm_num [Ticks.pow16]
  exact (Ticks.jump (f.pt h) pd d (by rw [add_comm]; exact r.2.2)).le

end
end Voronoi.RampRows
