import Voronoi.RampRows.Transfer

/-!
# Per-pair centers and locally increasing diameters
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

def table (S : Sample R3 (some d)) (X : Fin n → Z → Finset S.label) (l : Z → S.label × S.label)
    (B : BranchRows.Selection n b k) : Table S Z b :=
  ⟨l,X B.core,X ∘ B.rows⟩

def center (f : Model S p) (X : Fin n → Z → Finset S.label) (B : BranchRows.Selection n b k)
    (z : Z) := f.pos (X B.core z)

def radius (S : Sample R3 (some d)) (X : Fin n → Z → Finset S.label)
    (B : BranchRows.Selection n b k) (j : Fin b) (z : Z) := S.d (X (B.rows j) z)

variable (g : BranchRows.Rows S.M s.coarse s.leaf (f.R.long e)
    (PairLists.Below s.coarse s.leaf) X V l E)
include g

theorem steps (B : BranchRows.Selection n b k) (pos : 2 ≤ K) (high : 4*K ≤ 16^k) :
    NodeRings.Steps V E (center f X B) (radius S X B) K := by
  refine ⟨fun z m j => S.positive_d _ (g.mem _ z m),
    fun _ _ u _ v eq j => close g u v eq B pos high j B.core B.core,?_⟩
  intro a x u y v eq i j lt
  have p := B.gap lt
  exact diameter g u v eq pos high (by omega : (B.rows i).val+k+2 < (B.rows j).val)

end
end Voronoi.RampRows
