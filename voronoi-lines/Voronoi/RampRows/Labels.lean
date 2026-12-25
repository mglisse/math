import Voronoi.RampRows.Anchor

/-!
# Each contact is within one diameter of the reference projection
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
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

variable (g : BranchRows.Rows S.M s.coarse s.leaf (f.R.long e)
    (PairLists.Below s.coarse s.leaf) X V l E)
include g

theorem hit (m₀ : z ∈ E) (i) :
    S.Hit (X i z) (l z).1 (l z).2 := by
  rw [← g.label i z m₀]
  exact f.roles.long (g.mem i z m₀) e

theorem full (m₀ : z ∈ E) (i) :
    Tilted.scale S (X i z) (l z).1 (l z).2 = S.d (X i z) := by
  rw [← g.label i z m₀]
  exact if_neg (not_lt.mpr (f.roles.reach (g.mem i z m₀) e))

theorem locate (m₀ : z ∈ E) (i) (a : Bool) :
    dist (S.Q (X i z) (Endpoint.side a (l z))) (f.pos (X i z)) ≤ S.d (X i z) := by
  apply Scene.any f (g.mem i z m₀)
  cases a
  · exact (hit g m₀ i).left
  exact (hit g m₀ i).right

theorem base (B : BranchRows.Selection n b k) (m₀ : z ∈ E) (a) :
    dist ((table S X l B).Q z a) (center f X B z) ≤
      3*initial (table S X l B) (Tilted.scale S) z := by
  change dist _ _ ≤ 3*Tilted.scale S (X B.core z) (l z).1 (l z).2
  rw [full g m₀]
  exact (locate g m₀ _ a).trans (le_mul_of_one_le_left
    (S.positive_d _ (g.mem _ z m₀)).le (by norm_num))

end
end Voronoi.RampRows
