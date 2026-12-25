import Voronoi.HighLists.Look
import Voronoi.ContactOrder.Altitude
import Voronoi.Breadth.Support
import Voronoi.Exponent.NormalGroups

/-!
# Record a displacement from the expected center
-/

namespace Voronoi.PoleShift

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder HighLists
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {K B γ ξ D : ℝ} {M N O P Q : R3}
variable {I I' : Finset S.label} {l l' : S.label}

/-- Use a full three-dimensional vector before choosing the common pole. -/
def offset (S : Sample R3 (some d)) (I : Finset S.label) (N : R3) := S.X I - S.r I • N

theorem change (a : I ∈ S.M) (N M : R3) :
    dist (offset S I N) (offset S I M) = S.r I * dist N M := by
  rw [dist_eq_norm,dist_eq_norm,offset,offset,sub_sub_sub_cancel_left,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (S.positive_r _ a),norm_sub_rev]

theorem foot (a : I ∈ S.M) (l : S.label) : offset S I (normal S I l) = S.Q I l := by
  rw [offset,ContactOrder.residual a,sub_sub_cancel]

theorem error (a : I ∈ S.M) (l : S.label) (N : R3) :
    dist (offset S I N) (S.Q I l) = S.r I * dist (normal S I l) N := by
  rw [dist_comm,← foot a l,change a]

structure Close (S : Sample R3 (some d)) (I : Finset S.label) (N : R3) (K : ℝ) : Prop where
  unit : ‖N‖ = 1
  mem : I ∈ S.M
  big : 1 ≤ K
  large : 20*K ≤ S.r I
  diam : S.d I ∈ Set.Icc (1:ℝ) 2
  box : ∀ l ∈ I, ‖S.Q I l‖ ≤ K
  near : ‖offset S I N‖ ≤ K

end
end Voronoi.PoleShift
