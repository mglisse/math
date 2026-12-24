import Voronoi.Cohesion.Leaner

/-!
# Ordering the ends of two continuations from the same vertex
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

/-- Start at x rather than taking the step into x. The path starting
with y is now one step longer, giving the required comparison. -/
theorem Basis.pair (p : Basis V E W D P k h M) (t : n ≤ h)
    (eq : V a x = V a y) (xy : P x y)
    (l : Arm V E P x (!a) n f) (r : Arm V E P y (!a) n g)
    (u : I ⊆ W) (s : k < I.card) : ∃ j ∈ I, D j f < D j g := by
  have b : Arm V E P x (!(!a)) (n+1) g := by
    rw [Bool.not_not]
    exact .step l.root eq xy r
  obtain ⟨j,w,z,_⟩ := p.witness t l b u s
  exact ⟨j,w,z⟩

/-- Order the whole intervals of possible last colors, with the
uncompressed order P breaking up unrelated vertices. -/
def apart (P : α → α → Prop) (D : ι → α → ℕ)
    (lo hi : Bool → α → α) (a : Bool) (i : ι) (x y : α) :=
  P x y ∧ D i (hi (!a) x) < D i (lo (!a) y)

theorem separated {lo hi : Bool → α → α} (s : Strict F P)
    (l : ∀ ⦃e⦄, e ∈ F → ∀ a, D j (lo a e) ≤ D j (hi a e)) (a : Bool) :
    Strict F (apart P D lo hi a j) := by
  refine ⟨fun _ m t => s.diff m t.1,?_⟩
  intro x y z u v w b c
  exact ⟨s.step u v w b.1 c.1,(b.2.trans_le (l v (!a))).trans c.2⟩

end
end Voronoi.Cohesion
