import Voronoi.Compass.Visits
import Voronoi.BranchRows.Sample
import Voronoi.PairLists.Paths

/-!
# Path and node lists with a common descendant in each column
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

structure Window (s : Scene f) (I : Finset (Finset S.label)) (u : Finset S.label → s.Cell)
    (A R₀ : Finset S.label → Finset S.label → Prop)
    (X : Fin n → Z → Finset S.label) (V : Bool → Z → β) (l : Z → S.label × S.label)
    (E : Finset Z) : Prop where
  test : Compass.Test (s:=s) I u A
  rows : BranchRows.Rows I u s.bottom f.R.short R₀ X V l E
  next : ∀ i j, i < j → ∀ x ∈ E, Compass.Next (s:=s) u A (X i x) (X j x)

def Link (s : Scene f) (I : Finset (Finset S.label)) (u : Finset S.label → s.Cell)
    (A R₀ : Finset S.label → Finset S.label → Prop) (w : s.Cell → ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, R₀ i j → R₀ j i → u i ≤ s.bottom j ∧ (w (u j) < w (u i) → A i j)

theorem window (o : Branches.Traversal w) (t : Compass.Test (s:=s) I u A)
    (b₀ : Link s I u A R₀ w) (g : RunLists.Observed I (w ∘ u) f.R.short R₀ X V l E) :
    Window s I u A R₀ (X ∘ Fin.rev) V l E := by
  have a₀ i j x (m : x ∈ E) := b₀ _ (g.mem i x m) _ (g.mem j x m)
    (g.same i j x m) (g.same j i x m)
  have z₀ := BranchRows.reverse o g (r:=s.bottom) (fun i j x m => (a₀ i j x m).1)
  refine ⟨t,z₀,?_⟩
  intro i j lt x m
  exact ⟨(z₀.label _ _ m).trans (z₀.label _ _ m).symm,z₀.along m lt,z₀.below _ _ _ m,
    (a₀ i.rev j.rev x m).2 (g.ord false _ _ (Fin.rev_lt_rev.mpr lt) _ m _ m rfl)⟩

namespace Window

variable (g : Window s I u A R₀ X V l E)
include g

theorem mem (m : x ∈ E) (i) : X i x ∈ I := g.rows.mem i _ m
theorem hit (m : x ∈ E) (i) : X i x ∈ S.M := g.test.sub (g.mem m i)
theorem time (m : x ∈ E) (i) : (u (X i x)).radius ≤ f.t (X i x) := g.test.time _ (g.mem m i)

end Window

end
end Voronoi.CompassRows
