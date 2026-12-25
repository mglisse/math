import Voronoi.RampRows.Advance

/-!
# Passing from the radius on one branch to the diameter on an incident branch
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

theorem growth (u : x ∈ E) (v : y ∈ E) (eq : V a₀ x = V a₀ y)
    (high : K ≤ 16^k) (gap : i₀.val+k+2 < i₁.val) :
    K*(s.coarse (X i₀ x)).radius ≤ S.d (X i₁ y) := by
  let i : Fin n := ⟨i₀.val+k+2,lt_trans gap i₁.isLt⟩
  have p : i₀.val+k+1 < i.val := Nat.lt_succ_self _
  have q : i < i₁ := gap
  exact (g.large u v eq high p).trans (advance g v q).1.le

theorem diameter (u : x ∈ E) (v : y ∈ E) (eq : V a₀ x = V a₀ y)
    (pos : 2 ≤ K) (high : 4*K ≤ 16^k) (gap : i₀.val+k+2 < i₁.val) :
    K*S.d (X i₀ x) ≤ S.d (X i₁ y) :=
  (mul_le_mul_of_nonneg_left (s.scale (g.mem i₀ x u)).le
    (by linarith only [pos] : 0 ≤ K)).trans
    (growth g u v eq (by linarith only [high,pos] : K ≤ 16^k) gap)

end
end Voronoi.RampRows
