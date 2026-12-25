import Voronoi.InsetRows.Order

/-!
# Testing recurrent names on the short pair in the coarse order
-/

namespace Voronoi.InsetRows

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Batch Inset
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {I : Finset (Finset S.label)} {K₀ L₀ : ℕ} {zone : Batch.Zone}
variable {κ : Type} {key : Finset S.label → κ}

def Paid (p : Plot.Parameters (some d)) (h N : ℕ) :=
  ∃ b D, 2 ≤ b ∧ RunLists.Cost 1 h (2*b) D N ∧
    ∀ {S : Sample R3 (some d)} {f : Model S p} {s : Scene f} {I : Finset (Finset S.label)}
      {w : s.Cell → ℕ} {κ : Type} {key : Finset S.label → κ},
      Branches.Traversal w → Names s I key →
        RunLists.Test I (w ∘ s.coarse) f.R.short (fun i j => key i = key j) h (2*b) D

theorem paid (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ) :
    Needle.Uniform (Paid p) (Rate .height 1) := by
  obtain ⟨R,k,t⟩ := DuoRows.scale p H
  refine ⟨_,RunLists.price (.const (2*BranchRows.span (2*b+1) k)) (.const J) 1,?_⟩
  intro h N low
  have g : 2 ≤ BranchRows.span (2*b+1) k := BranchRows.big (Nat.succ_pos _)
  refine ⟨_,_,g,⟨by omega,low⟩,?_⟩
  intro S f s I w κ key o a
  exact ordered (a.between o) (CompassRows.test cfg pc t o a.test
    fun _ m _ n e _ => ⟨a.share m n e,fun _ => e⟩)

end
end Voronoi.InsetRows
