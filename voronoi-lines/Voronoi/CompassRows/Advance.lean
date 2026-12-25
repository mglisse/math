import Voronoi.CompassRows.Gap

/-!
# A last visit certifies the angle at both ends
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

namespace Window

variable (g : Window s I u A R₀ X V l E)
include g

theorem advance (B : BranchRows.Selection n (b+1) k) (t : DuoRows.Scale p H R k)
    (m : x ∈ E) (a : y ∈ E) (eq : V e x = V e y) (lt : j₀ < j₁) :
    Duo.Advance s (sizeAt s u X B x) (X (B.rows j₀.castSucc) y) (X (B.rows j₁.castSucc) y) := by
  have g₁ := B.rows.strictMono (Fin.castSucc_lt_castSucc_iff.mpr lt)
  have g₂ := B.rows.strictMono (Fin.castSucc_lt_last j₁)
  have v₀ := g.next _ _ g₁ _ a
  have h₀ := g.test.advance (g.mem a _) (g.mem a _) (g.mem a _) v₀
    (g.next _ _ g₂ _ a) (g.rows.below _ _ _ a)
  refine ⟨v₀.pair,h₀.turn,?_⟩
  intro o
  rw [mul_assoc]
  exact t.angular (pos ..) (g.low B t m a eq j₀.castSucc) (h₀.last o)

end Window

end
end Voronoi.CompassRows
