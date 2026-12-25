import Voronoi.PoleShift.Offset

/-!
# Height, horizontal displacement and tilt from a single offset bound
-/

namespace Voronoi.PoleShift

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder HighLists
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {K B γ ξ D : ℝ} {M N O P Q : R3}
variable {I I' : Finset S.label} {l l' : S.label}

namespace Close
variable (c : Close S I N K)
include c

theorem height : |S.Z N I - S.r I| ≤ K :=
  (Grouping.offset_height c.unit _ _).trans c.near

theorem lower : S.r I/2 ≤ S.Z N I := by
  linarith only [(abs_le.mp c.height).1,c.big,c.large]

theorem upper : S.Z N I ≤ 2*S.r I := by
  linarith only [(abs_le.mp c.height).2,c.big,c.large]

theorem turn (a : l ∈ I) : ‖normal S I l-N‖ ≤ 2*K/S.r I := by
  rw [le_div_iff₀ (S.positive_r _ c.mem),mul_comm,← dist_eq_norm,← error c.mem,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith only [c.near,c.box _ a])

theorem high : HighAt S I N (4*K) := by
  refine ⟨c.diam,by linarith only [c.big,c.large,c.lower],?_⟩
  intro l a
  have p := S.positive_r _ c.mem
  have q : 0 < S.Z N I := (half_pos p).trans_le c.lower
  refine ⟨le_rfl,((Grouping.offset_horizontal c.unit _ _).trans c.near).trans ?_,
    (c.box _ a).trans ?_,(ContactOrder.tilt (i:=S.L l) (X:=S.X I) (r:=S.r I)
      (c.turn a)).trans ?_⟩
  · linarith only [c.big]
  · linarith only [c.big]
  rw [div_le_div_iff₀ p q]
  linarith only [mul_le_mul_of_nonneg_left c.upper (zero_le_one.trans c.big)]

end Close

end
end Voronoi.PoleShift
