import Voronoi.RationalGrid.Integers

/-!
# All finite families can be observed on an integer grid
-/

namespace Voronoi.RationalGrid

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {K : Type} {p : α → Form} {z : ι → ℝ}

theorem transform [Fintype α] [Fintype ι] (z : ι → ℝ) (p : α → Form) :
    ∃ t L c M, Grid z p t L c M := by
  obtain ⟨q,g,u⟩ := rational z p
  obtain ⟨D,B,s,c,M,b,h⟩ := whole fun x : ι × α => at_sample q x.1 x.2
  refine ⟨(cast q).1,fun e => rescale D B ((cast q).2 e),fun i e => c (i,e),M,
    g,fun i e => b (i,e),?_,?_⟩
  · intro i e
    rw [rescaled,read]
    exact h (i,e)
  intro i e f w
  have v := add_lt_add_left (mul_lt_mul_of_pos_left (u i e f w) s) B
  exact (Nat.cast_lt (α:=ℝ)).mp (by rw [← h (i,e),← h (i,f)]; exact v)

end
end Voronoi.RationalGrid
