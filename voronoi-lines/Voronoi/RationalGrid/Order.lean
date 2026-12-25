import Voronoi.RationalGrid.Dense

/-!
# Perturb the heights and affine functions simultaneously
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

def at_sample (q : Input α ι ℚ) (i : ι) (e : α) : ℚ := (q.2 e).1 * q.1 i + (q.2 e).2

theorem read (q : Input α ι ℚ) (i : ι) (e : α) :
    value ((cast q).2 e) ((cast q).1 i) = (at_sample q i e : ℝ) := by
  simp [value,cast,at_sample]

theorem rational [Finite α] [Finite ι] (z : ι → ℝ) (p : α → Form) :
    ∃ q : Input α ι ℚ, Keeps z (cast q).1 ∧
      ∀ i e f, value (p e) (z i) < value (p f) (z i) →
        (at_sample q i e : ℝ) < (at_sample q i f : ℝ) := by
  obtain ⟨q,h⟩ := approx cast dense entries cont (z,p)
  refine ⟨q,fun i j => h (.inl i) (.inl j),?_⟩
  intro i e f u
  rw [← read,← read]
  exact h (.inr (i,e)) (.inr (i,f)) u

end
end Voronoi.RationalGrid
