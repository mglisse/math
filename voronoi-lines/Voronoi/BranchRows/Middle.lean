import Voronoi.BranchRows.Reverse

/-!
# Every intermediate observation on a shared line is inside the earlier subtree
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

theorem middle (m : u ∈ E) (b : v ∈ E) (g : V a u = V a v) (lo : t < i) (hi : i < j) :
    q (X j v) < q (X i u) := by
  obtain ⟨w,ord,d⟩ := s.order
  have x := d a i j hi u m v b g
  have y := d a t i lo v b u m g.symm
  exact lt_of_le_not_ge (ord.between (s.along b (lo.trans hi)).le x.le y.le)
    (fun h => x.not_ge (ord.mono h))

theorem across (m : u ∈ E) (b : v ∈ E) (g : V a u = V a v) (gap : i.val+1 < j.val) :
    q (X j v) < q (X i u) := by
  let t : Fin n := ⟨i.val+1,lt_trans gap j.isLt⟩
  have lo : i < t := Nat.lt_succ_self _
  have hi : t < j := gap
  exact (s.middle m b g lo hi).trans (s.along m lo)

end Rows

end
end Voronoi.BranchRows
