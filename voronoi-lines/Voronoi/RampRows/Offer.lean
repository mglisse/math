import Voronoi.RampRows.Test

/-!
# Combining all initial and coarse lists at the same price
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

theorem merge {A B : ℕ → ℕ → Prop}
    (x : Needle.Uniform A (Rate .height 1)) (y : Needle.Uniform B (Rate .height 1)) :
    Needle.Uniform (fun h N => A h N ∧ B h N) (Rate .height 1) := by
  obtain ⟨f,p,a⟩ := x
  obtain ⟨g,q,b⟩ := y
  exact ⟨_,p.add q,fun h N v => ⟨a h N ((Nat.le_add_right ..).trans v),
    b h N ((Nat.le_add_left ..).trans v)⟩⟩

def Launch (p : Plot.Parameters (some d)) (F h N : ℕ) :=
  PlotLists.Offer p F h N ∧ Coarse p F h N

theorem launch (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (F : ℕ) :
    Needle.Uniform (Launch p F) (Rate .height 1) :=
  merge (PlotLists.offer cfg pc F) (coarse cfg pc F)

theorem Launch.fine (a : Launch p F h N) (s : Scene f) {w w' : s.Cell → ℕ}
    (eq : levels S.n = h) (tree : Branches.Tree s.Cell F) (ord : Branches.Walks w w') :
    CellLists.Provides S.M s.fine s.bottom f.R.short w w' N :=
  (a.1 s eq tree ord).fine

end
end Voronoi.RampRows
