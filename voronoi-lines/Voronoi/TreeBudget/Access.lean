import Voronoi.PathEvents.Lower
import Voronoi.FourthGrid.Price

/-!
# Obtaining the outgoing lists in one traversal from a budget on nodes
-/

namespace Voronoi.TreeBudget

open Finset Exponent Exponent.Count Rounding Branches
open scoped Classical
noncomputable section

variable {α ι β γ : Type} [Fintype α] [LinearOrder α] [Fintype ι]
variable [Fintype γ] [PartialOrder γ]
variable {p q : ι → γ} {g : ι → Finset α} {w v : γ → ℕ}
variable {C D F G K L M n m h k : ℕ}

/-- The order on the selected nodes is induced by the traversal.
Only the greedy visits to a pair have to supply nodes. -/
def Available (g : ι → Finset α) (p q : ι → γ) (w : γ → ℕ) (C D : ℕ) :=
  ∀ [LinearOrder ι] {z : ι → ι} {B : α × α → Finset ι},
    Times p q w z → Spans.Visits g z B →
  ∃ (κ : Type) (_ : LinearOrder κ) (_ : Nonempty κ) (u : κ → γ) (v : ι → κ)
    (A : α × α → Finset κ), StrictMono (w ∘ u) ∧ (∀ i, u (v i) = q i) ∧
    Rounding.Budget A (C*(support (univ.image g)).card) D ∧
    ∀ e i, i ∈ B e → ∃ z ∈ A e, p i ≤ u z ∧ u z ≤ q i

def bill (C : ℕ) := 16 * (4 * (2*C))
def neighbors (D : ℕ) := 4 * Rounding.scale (2*D)

omit [Fintype γ] in
theorem access (o : Traversal w) (low : ∀ i, p i ≤ q i) (size : ∀ i, (g i).card ≤ 4)
    (pos : 0 < (support (univ.image g)).card) (pc : 0 < C) (a : Available g p q w C D) :
    ∃ H out, Reader g p q w H out ∧
      (∑ e, (H e).card) ≤ bill C * (support (univ.image g)).card ∧
      ∀ a x, (out a x).card ≤ neighbors D := by
  obtain ⟨t,z,s⟩ := arrange p q w fun i => o.mono (low i)
  obtain ⟨B,hits⟩ := Spans.visits g s.low
  obtain ⟨κ,ord,ne,u,v,A,m,e,h,l⟩ := a s hits
  obtain ⟨f⟩ := flow (PathEvents.visits o s hits m e h l) (hits.small size) (by positivity)
  refine ⟨_,_,read s f hits,?_,table_size _ _ _⟩
  exact (sum_le_sum (fun e _ => card_image_le)).trans
    ((Spans.points_size f).trans_eq (by unfold bill; ring))

end
end Voronoi.TreeBudget
