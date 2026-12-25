import Voronoi.Spines.Ordered

/-!
# From agreement along a path to agreement on integer lists
-/

namespace Voronoi.Spines

open Finset Orchard Panels Agreement Synchrony
open scoped Classical
noncomputable section

variable {a b c d i j k l r s t u n m h p q M : ℕ} {A B S T : Finset ℕ}
variable {F G : Rule} {f g : ℕ → ℕ} {x : Point M}
open Repetition (row bits)

theorem meets (p : Mark F M) (q : Mark G M) (h : Resolve F G M n) :
    Meet F G M (ask n) := by
  intro A B f z b a
  change Rising (2*(2*n+1)+1+2) f at z
  change ∀ i < 2*(2*n+1)+1+2, f i ≤ M at b
  change Alternate (2*(2*n+1)+1+2) A B f at a
  by_cases e : ∃ i, i+1 < 2*(2*n+1)+1 ∧ Agreement.next f i = Agreement.next f (i+1)
  · obtain ⟨i,l,y⟩ := e
    exact adjacent z a b (by omega : i+3 < 2*(2*n+1)+1+2) y p q
  push Not at e
  obtain ⟨g,m⟩ := select (2*n+1) (by omega) (fun _ l => valley z (by omega)) e
  exact ordered z a b m h

theorem asymm (u : Own F (bits M))
    (p : Meet F (Agreement.cuts r (bits M)) (bits M) (mixed r)) :
    Meet (make r M F) (Agreement.cuts (r+1) M) M (mixed (r+1)) := by
  refine meets (n := partly r) (mark_make u) (mark_expensive M r) ?_
  intro A B x i j a b t R
  exact first p t R (panel a F r) (first_line b j r)

theorem symm (u : Own F (bits M))
    (p : Meet F (Agreement.cuts r (bits M)) (bits M) (mixed r))
    (q : Meet F F (bits M) (Panels.all r)) :
    Meet (make r M F) (make r M F) M (Panels.all (r+1)) := by
  refine meets (n := fully r) (mark_make u) (mark_make u) ?_
  intro A B x i j a b t R
  exact second p q t R (panel a F r) (panel b F r)

end
end Voronoi.Spines
