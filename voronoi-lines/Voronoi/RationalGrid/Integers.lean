import Voronoi.RationalGrid.Shift

/-!
# Rescale each affine function while preserving its comparisons
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

def rescale (D B : ℝ) (p : Form) : Form := (D*p.1,D*p.2 + B)

theorem rescaled (D B : ℝ) (p : Form) (z : ℝ) :
    value (rescale D B p) z = D * value p z + B := by
  simp only [value,rescale]
  ring

structure Grid (z : ι → ℝ) (p : α → Form)
    (t : ι → ℝ) (L : α → Form) (c : ι → α → ℕ) (M : ℕ) : Prop where
  times : Keeps z t
  cap : ∀ i e, c i e ≤ M
  exact : ∀ i e, value (L e) (t i) = (c i e : ℝ)
  order : ∀ i e f, value (p e) (z i) < value (p f) (z i) → c i e < c i f

end
end Voronoi.RationalGrid
