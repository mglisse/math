import Voronoi.Alternation.Orders

/-!
# An iterated logarithm of the number of cuts
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {how : WalkTest.Method}
variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count
variable {X : ι → Measure β h} {D : Data α ι h}

open Agreement

theorem cost_bound (how : WalkTest.Method) (b r : ℕ) : Bound r (cost how b (r+1)) := by
  have x : Bound r (price how b (r+1)) := (Bound.const 1).add (WalkTest.at_power how b r)
  have y : Bound r (expense how b (r+1)) := (Bound.const _).mul x
  exact (Bound.const 2).mul (expand_bound (expand_bound y _) _)

/-- The layer count and constant depend on the target depth r and
the number k of exceptions allowed on each small test. -/
theorem iterated (r k : ℕ) :
    ∃ b L : ℕ, ∀ {α β : Type} {v w : α → β} {E : Finset α}
      {h : ℕ} {D : Data α (Fin b) h},
      Good D v w E k → SimplePair v w E →
      E.card ≤ L*(steps r h+1)*((E.image v).card + (E.image w).card) := by
  let b := layers .compression k (r+2)
  obtain ⟨L,l⟩ := Recursive.linear_bound (cost_bound .compression (Fintype.card (Fin b)) (r+1))
  refine ⟨b,L,?_⟩
  intro α β v w E h D g s
  have y := orient g s (show layers .compression k (r+2) ≤ Fintype.card (Fin b) by rw [Fintype.card_fin])
  exact Thin.mono (Thin.of_charged y) (l h)

end
end Voronoi.Alternation
