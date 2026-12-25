import Voronoi.BranchRows.Middle

/-!
# Each extra row contributes a factor sixteen
-/

namespace Voronoi.BranchRows

open Finset Branches SpatialTree RunLists
open scoped Classical
noncomputable section

variable {ι α β Z : Type} {I : Finset ι} {E W : Finset Z} {z u v : Z}
variable {n b m k h : ℕ} {a : Bool} {V : Bool → Z → β} {l : Z → α × α}
variable {U : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {q r : ι → Node f} {w : Node f → ℕ} {e : ι → α × α}
variable {R : ι → ι → Prop} {X : Fin n → Z → ι} {i j t : Fin n}

namespace Rows
variable (s : Rows I q r e R X V l E)
include s

theorem growth (m : u ∈ E) (b : v ∈ E) (g : V a u = V a v) (k : ℕ)
    (gap : i.val+k+1 < j.val) :
    16^k*(q (X i u)).radius ≤ (q (X j v)).radius := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,one_mul]
    exact f.strict.monotone (Node.higher (s.across m b g gap).le)
  | succ k ih =>
    let t : Fin n := ⟨i.val+1,by omega⟩
    have low : i < t := Nat.lt_succ_self _
    have hi : t.val+k+1 < j.val := by change i.val+1+k+1 < j.val; omega
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Node.gap (Node.ht (s.along m low))) (by positivity)).trans (ih hi)

end Rows

end
end Voronoi.BranchRows
