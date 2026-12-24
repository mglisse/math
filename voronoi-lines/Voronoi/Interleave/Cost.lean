import Voronoi.Interleave.Selection
import Voronoi.Log.PlaneSteps

/-!
# An iterated logarithm for ordered graphs in slices
-/

namespace Voronoi.Interleave

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {how : WalkTest.Method}
variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Scene β h}
variable {X : ι → Scene β h} {U W : Finset ι} {R : Bool → α → α} {N : ℕ}


open Agreement Exponent Exponent.Count

theorem cost_bound (how : WalkTest.Method) (b r : ℕ) : Bound r (cost how b (r+1)) := by
  have p : Bound r (price how b (r+1)) := (Bound.const _).mul (WalkTest.at_power how b r)
  exact (Bound.const 2).mul (expand_bound (expand_bound p _) _)

def fee (how : WalkTest.Method) (b r h : ℕ) := cost how b r h + cost how b r h

theorem fee_bound (how : WalkTest.Method) (b r : ℕ) : Bound r (fee how b (r+1)) :=
  (cost_bound how b r).add (cost_bound how b r)

variable [Fintype β] [DecidableEq β] {G : β → β → Prop} {left : β → Prop}
variable {Y : Fin b → Scene β h} {q : ℕ}

/-- Only the pairwise checks and the orientation of the edges are needed. -/
theorem finish (c : Checks Y G k) (big : layers how k r ≤ b)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (inc : ∀ ⦃x y⦄, G x y → ∀ t, (Y t).r x < (Y t).r y) :
    Sparse univ G q (fee how b r h) := by
  let V (t : Bool) (e : Sweep.Edges G) := if t then e.val.2 else e.val.1
  have s : SimplePair (V false) (V true) univ :=
    fun _ _ _ _ a b => Subtype.ext (Prod.ext a b)
  have g : Good Y V univ k := fun e f _ _ => c e.property f.property
  have y := orient g s (fun t e _ => inc e.property t)
    (show layers how k r ≤ Fintype.card (Fin b) by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at y
  exact y.sparse lr (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)


end
end Voronoi.Interleave
