import Voronoi.CompassRows.Window
import Voronoi.DuoRows.Scale

/-!
# Use one early cell to locate both ends of all incident pairs
-/

namespace Voronoi.CompassRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Duo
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
variable {I : Finset (Finset S.label)} {D : ℕ}
variable {A R₀ : Finset S.label → Finset S.label → Prop}

def sizeAt (s : Scene f) (u : Finset S.label → s.Cell) (X : Fin n → Z → Finset S.label)
    (B : BranchRows.Selection n b k) (x : Z) := 1000*(u (X B.core x)).radius

def center (s : Scene f) (u : Finset S.label → s.Cell) (X : Fin n → Z → Finset S.label)
    (B : BranchRows.Selection n b k) (x : Z) := (u (X B.core x)).center

theorem pos (s : Scene f) (u : Finset S.label → s.Cell) (X : Fin n → Z → Finset S.label)
    (B : BranchRows.Selection n b k) (x : Z) : 0 < sizeAt s u X B x :=
  mul_pos (by norm_num) (u _).pos

namespace Window

variable (g : Window s I u A R₀ X V l E)
include g

theorem low (B : BranchRows.Selection n b k) (t : DuoRows.Scale p H R k)
    (m : x ∈ E) (a : y ∈ E) (eq : V e x = V e y) (i : Fin b) :
    R*sizeAt s u X B x ≤ (u (X (B.rows i) y)).radius := by
  apply t.low (u _).pos.le
  exact g.rows.growth m a eq k (by have := B.first i; omega)

theorem locate (B : BranchRows.Selection n b k) (t : DuoRows.Scale p H R k)
    (m : x ∈ E) (a : y ∈ E) (eq : V e x = V e y) (i : Fin b) :
    Located f (center s u X B x) (sizeAt s u X B x) (X (B.rows i) y) := by
  apply t.locate (g.hit a _) (pos ..) ((g.low B t m a eq i).trans (g.time a _))
  intro o
  rw [dist_comm]
  exact (inside s (g.hit a _) (g.rows.contains m a eq B.many _) o).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (u _).pos.le)

theorem tiny (B : BranchRows.Selection n b k) (t : DuoRows.Scale p H R k)
    (m : x ∈ E) (i : Fin b) : H*sizeAt s u X B x ≤ f.t (X (B.rows i) x) :=
  (mul_le_mul_of_nonneg_right t.high (pos ..).le).trans
    ((g.low B t (e:=false) m m rfl i).trans (g.time m _))

end Window

end
end Voronoi.CompassRows
