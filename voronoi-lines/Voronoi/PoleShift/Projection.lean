import Voronoi.PoleShift.Chord

/-!
# The horizontal test after choosing a common pole
-/

namespace Voronoi.PoleShift

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder HighLists
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {K B γ ξ D : ℝ} {M N O P Q : R3}
variable {I I' : Finset S.label} {l l' : S.label}

theorem project {X Y : R3} (unit : ‖N‖ = 1) :
    dist (Height.h N X) (Height.h N Y) ≤ dist X Y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact h_bound unit _

theorem point (unit : ‖N‖ = 1) :
    dist (S.W N I) (Height.h N O) ≤ dist (offset S I N) O := by
  rw [Sample.W,dist_eq_norm,dist_eq_norm,← map_sub,offset,sub_right_comm]
  exact Grouping.offset_horizontal unit _ _

/-- Codes for the full offsets and the original contacts suffice. -/
theorem look (c : Close S I N K) (small : S.r I * dist M N ≤ ξ/4)
    (center : dist (offset S I M) O < ξ/4)
    (left : dist (S.Q I l) P < ξ/2) (right : dist (S.Q I l') Q < ξ/2) :
    Look S I l l' N (Height.h N O) (Height.h N P) (Height.h N Q) (4*K) ξ := by
  refine ⟨c.high,(point c.unit).trans_lt ?_,(project c.unit).trans_lt left,
    (project c.unit).trans_lt right⟩
  have b := dist_triangle (offset S I N) (offset S I M) O
  rw [change c.mem,dist_comm N M] at b
  linarith only [b,center,small]

end
end Voronoi.PoleShift
