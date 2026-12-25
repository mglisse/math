import Voronoi.CompassRows.Graph

/-!
# The cost of lists for both uses of the compass test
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

def Paid (p : Plot.Parameters (some d)) (F h N : ℕ) :=
  ∃ b D, RunLists.Cost F h b D N ∧
    ∀ {S : Sample R3 (some d)} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
      {u : Finset S.label → s.Cell} {w : s.Cell → ℕ} {A R₀ : Finset S.label → Finset S.label → Prop},
      Branches.Traversal w → Compass.Test (s:=s) I u A → Link s I u A R₀ w →
        RunLists.Test I (w ∘ u) f.R.short R₀ h b D

theorem paid (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) (F : ℕ) :
    Needle.Uniform (Paid p F) (Rate .height 1) := by
  obtain ⟨R,k,t⟩ := DuoRows.scale p H
  refine ⟨_,RunLists.price (.const (BranchRows.span (2*b+1) k)) (.const J) F,?_⟩
  intro h N low
  exact ⟨_,_,⟨BranchRows.big (Nat.succ_pos _),low⟩,fun o a b₀ => test cfg pc t o a b₀⟩

end
end Voronoi.CompassRows
