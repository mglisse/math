import Voronoi.BranchRows.Gap

/-!
# A small common cell for all observations of two incident pairs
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

theorem contains (m : u ∈ E) (b : v ∈ E) (g : V a u = V a v)
    (l : 1 < t.val) (i : Fin n) : q (X t u) ≤ r (X i v) := by
  let j : Fin n := ⟨0,by omega⟩
  exact (s.across b m g.symm (i:=j) l).le.trans (s.below j i v b)

theorem large {K : ℝ} (m : u ∈ E) (b : v ∈ E) (g : V a u = V a v)
    (high : K ≤ 16^k) (gap : i.val+k+1 < j.val) :
    K*(q (X i u)).radius ≤ (q (X j v)).radius :=
  (mul_le_mul_of_nonneg_right high (q _).pos.le).trans (s.growth m b g k gap)

theorem pick (t : Fin b ↪o Fin n) : Rows I q r e R (X ∘ t) V l E := by
  obtain ⟨w,o,d⟩ := s.order
  exact ⟨s.copies,fun i => s.mem _,fun i => s.label _,fun i j => s.same _ _,
    fun i j => s.below _ _,w,o,fun a _ _ lt => d a _ _ (t.strictMono lt)⟩

end Rows

end
end Voronoi.BranchRows
