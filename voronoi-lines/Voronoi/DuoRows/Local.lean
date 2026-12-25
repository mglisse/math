import Voronoi.Duo.Rows
import Voronoi.PlaneCopies.Count

/-!
# Pair comparisons in neighborhoods of individual columns
-/

namespace Voronoi.DuoRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression Dial Duo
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
variable {O : Z → R3} {T : Z → ℝ}
variable {Y : Fin (2*n) → Z → Finset S.label}
open Strides (step between)

/-- Each column x supplies a ball covering the rows of every column
incident to x. The turn and its clearance can be tested at that scale. -/
structure Rows (s : Scene f) (V : Bool → Z → β) (l : Z → S.label × S.label)
    (E : Finset Z) (X : Fin n → Z → Finset S.label) (O : Z → R3) (T : Z → ℝ)
    (H : ℝ) : Prop where
  copies : StarTriples.Bounded V l E 1
  edge : ∀ x ∈ E, ∀ i, f.R.short (X i x) = l x
  loc : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i, Located f (O x) (T x) (X i y)
  tiny : ∀ x ∈ E, ∀ i, H*T x ≤ f.t (X i x)
  gap : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i j, i < j →
    Gap f (T x) (X i x) (X j y)
  rise : ∀ e, ∀ x ∈ E, ∀ y ∈ E, V e x = V e y → ∀ i j, i < j →
    Advance s (T x) (X i y) (X j y)

namespace Rows

variable (b₀ : Rows s V l E X O T H)
include b₀

theorem self (m : x ∈ E) (i) : Located f (O x) (T x) (X i x) :=
  b₀.loc false _ m _ m rfl i

theorem label (m : x ∈ E) (i) (e) : f.R.atEnd e (X i x) = Endpoint.side e (l x) := by
  rw [← b₀.edge _ m i]
  rfl

theorem hit (m : x ∈ E) (i) : S.Hit (X i x) (l x).1 (l x).2 := by
  rw [← b₀.edge _ m i]
  exact (f.chord (b₀.self m i).mem).hit

theorem close (m : x ∈ E) (u₀ : y ∈ E) (eq : V e x = V e y) (i j o) :
    dist (S.Q (X i x) (l x).1) (S.Q (X j y) (Endpoint.side o (l y))) ≤ 2*T x := by
  rw [← b₀.label u₀ j o,← show f.R.atEnd false (X i x) = (l x).1 from b₀.label m i false]
  rw [two_mul]
  exact (dist_triangle_right _ _ (O x)).trans
    (add_le_add ((b₀.self m i).near false) ((b₀.loc _ _ m _ u₀ eq j).near o))

end Rows

end
end Voronoi.DuoRows
