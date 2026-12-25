import Voronoi.RampRows.Growth

/-!
# One spare observation transfers the full upper scale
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

theorem transfer (u : x ∈ E) (v : y ∈ E) (eq : V a₀ x = V a₀ y)
    (pos : 2 ≤ K) (high : 4*K ≤ 16^k) (gap : i₀.val+k+3 < i₁.val) :
    K*Tilted.start f.t (X i₀ x) ≤ S.d (X i₁ y) := by
  let i : Fin n := ⟨i₀.val+1,by omega⟩
  have p : i₀ < i := Nat.lt_succ_self _
  have q : i.val+k+2 < i₁.val := by change i₀.val+1+k+2 < i₁.val; omega
  exact (mul_le_mul_of_nonneg_left (advance g u p).2 (by linarith only [pos] : 0 ≤ K)).trans
    (diameter g u v eq pos high q)

theorem close (u : x ∈ E) (v : y ∈ E) (eq : V a₀ x = V a₀ y)
    (B : BranchRows.Selection n b k) (pos : 2 ≤ K) (high : 4*K ≤ 16^k) (j : Fin b) (t t' : Fin n) :
    K*dist (f.pos (X t x)) (f.pos (X t' y)) ≤ S.d (X (B.rows j) x) := by
  have h := s.within (g.mem t x u) (g.mem t' y v) (g.below B.core t x u)
    (g.contains u v eq B.many t')
  have p := B.first j
  have a := growth g u u (a₀:=false) rfl high
    (by omega : B.core.val+k+2 < (B.rows j).val)
  exact (mul_le_mul_of_nonneg_left h (by linarith only [pos] : 0 ≤ K)).trans
    ((by ring : K*(4*(s.coarse (X B.core x)).radius) = 4*K*(s.coarse (X B.core x)).radius).trans_le a)

end
end Voronoi.RampRows
