import Voronoi.Width.Thick
import Voronoi.Travel.Scene

/-!
# Round a Lipschitz scale without splitting into colors
-/

namespace Voronoi.KeyNet

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {ι Y : Type} [MetricSpace Y] {A : Finset ι} {f p : ι → Y} {s : ι → ℝ} {i j : ι}

structure Round (A : Finset ι) (f : ι → Y) (s : ι → ℝ) (p : ι → Y) : Prop where
  near : ∀ i ∈ A, dist (f i) (p i) ≤ s i/1000
  gap : ∀ i ∈ A, ∀ j ∈ A, 0 < dist (p i) (p j) → s i ≤ 4000*dist (p i) (p j)
  same : ∀ i ∈ A, ∀ j ∈ A, p i = p j → s i ≤ 2*s j

/-- The greedy representatives alone give the weak separation used here.
They need no packing bound on the ambient space. -/
theorem round (w : Grouping.Spacing A f s s) : ∃ p, Round A f s p := by
  obtain ⟨T,g,h⟩ := w.centers (Subset.refl A)
  have short (i) (m : i ∈ A) : dist (f i) (f (g i)) ≤ s i/1000 :=
    (h.close _ m).trans (div_le_div_of_nonneg_right (h.minimal _ m) (by norm_num))
  refine ⟨fun i => f (g i),short,?_,?_⟩
  · intro i l j m u
    have ne : g i ≠ g j := fun e => u.ne' (by rw [e,dist_self])
    have b := h.sep _ (h.chosen _ l) _ (h.chosen _ m) ne
    linarith only [w.lip _ l _ (h.center (h.chosen _ l)),h.close _ l,b,u]
  intro i l j m eq
  have b := dist_triangle_right (f i) (f j) (f (g i))
  have v := short _ l
  rw [eq] at v b
  linarith only [v,b,short _ m,w.lip _ l _ m,w.pos _ m]

end
end Voronoi.KeyNet
