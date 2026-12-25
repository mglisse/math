import Voronoi.PlaneCuts.Draw

/-!
# The number of alternatives and of changes is absolute
-/

namespace Voronoi.PlaneCuts

open Finset Log Exponent Exponent.Nearest LiftedSlice ThomCuts
open scoped Classical
noncomputable section


/-- The selected indices may change arbitrarily often along the layers.
It is the functions attached to fixed indices that have bounded crossings. -/
def Supply (n m : ℕ) :=
  ∀ {α β ι : Type} [Fintype α] {v w : α → β} {R : ι → Layer v w R3}
    {G : Gate R3} {A : β → Site R3} {s : β → Bool} {H : ι → ℝ} {k h : ℕ},
      Common R G A s H → Tested R k → (Fintype.card α)^2 ≤ 2^h →
      ∃ D : Cut.Data α ι h, Cut.Good D v w univ k ∧ Nonempty (Menu D.p H (Bool × Fin n) m)

theorem uniform : ∃ n m : ℕ, 1 ≤ n ∧ Supply n m := by
  obtain ⟨n,m,p,⟨c⟩⟩ := choices 4
  refine ⟨n,m,p,?_⟩
  intro α β ι _ v w R G A s H k h
  exact tested c

end
end Voronoi.PlaneCuts
