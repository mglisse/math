import Voronoi.DuoRows.Local

/-!
# Comparing incident columns through a spare row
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

namespace Rows

variable (b₀ : Rows s V l E Y O T H)
include b₀

theorem move (m : x ∈ E) (u₀ : y ∈ E) (eq : V e x = V e y) (lt : i₀ < i₁) :
    Stations.Move S (axis s e) (f.t (Y (step i₀) x)) (Y (step i₀) x) (l x).1
      (Y (step i₁) y) (l y).1 := by
  obtain ⟨g,h⟩ := between lt
  have v₀ := b₀.rise _ _ m _ u₀ eq _ _ h
  have u₁ := b₀.copies.fixed e m u₀ eq
  have w₀ := (b₀.label m (step i₀) e).trans (u₁.trans (b₀.label u₀ (Strides.mid i₀) e).symm)
  rw [← b₀.edge _ m (step i₀),← b₀.edge _ u₀ (step i₁)]
  exact incident (b₀.self m _) (b₀.loc _ _ m _ u₀ eq _) (b₀.loc _ _ m _ u₀ eq _)
    w₀ (b₀.gap _ _ m _ u₀ eq _ _ g) v₀

theorem agree (m : x ∈ E) (lt : i₀ < i₁) (e : Bool) : axis s false = axis s e := by
  have w₀ := (b₀.self m (step i₀)).mem
  have d₀ := Stations.Move.agree (b₀.move (e:=false) m m rfl lt) (b₀.move (e:=e) m m rfl lt)
    w₀ (f.pt w₀)
  unfold Dial.axis
  rw [d₀]

end Rows

end
end Voronoi.DuoRows
