import Voronoi.CompassRows.Price
import Voronoi.Compass.WideTest

/-!
# Wide paths and repeated starts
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

namespace Paid
variable (g : Paid p F h N)
include g

theorem path (o : Branches.Walks w w') (t : Compass.Test (s:=s) I u (fun i j => u j < v i)) :
    PairLists.PathTest I v u s.bottom f.R.short w w' h F N := by
  obtain ⟨b,D,c,z⟩ := g
  have a {w : s.Cell → ℕ} (a : Branches.Traversal w) :
      PairLists.Route I v u s.bottom f.R.short w h b D :=
    z a t fun _ _ _ _ p q => ⟨p.1,q.2⟩
  exact ⟨b,D,c,a o.left,a o.right⟩

theorem wide (s : Scene f) {w w' : s.Cell → ℕ} (o : Branches.Walks w w') (a : Shelter.Clean f) :
    PairLists.PathTest S.M s.wide s.fine s.bottom f.R.short w w' h F N :=
  g.path o (Compass.wide_test s a)

theorem starts (o : Branches.Traversal w)
    (t : Compass.Test (s:=s) I u (fun i j => u i ≤ v j))
    (l : ∀ i ∈ I, r i ≤ v i ∧ v i ≤ s.bottom i) :
    ∃ b D, RunLists.Cost F h b D N ∧ PairLists.Repeated I u r f.R.short w h b D := by
  obtain ⟨b,D,c,z⟩ := g
  refine ⟨b,D,c,z o t ?_⟩
  intro i _ j m a _
  have g : u i ≤ v j := le_trans a (l j m).1
  exact ⟨g.trans (l j m).2,fun _ => g⟩

end Paid

end
end Voronoi.CompassRows
