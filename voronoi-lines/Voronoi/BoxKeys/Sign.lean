import Voronoi.KeyNet.Bands
import Voronoi.TurnKeys.Data
import Voronoi.SlabWalk.Cost

/-!
# A finite choice of directions reading a displacement
-/

namespace Voronoi.BoxKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet Tier GraphCopies PlaneCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

def Reads (U B : R3) := ‖B‖ ≤ 2*inner ℝ U B

theorem Reads.positive (r : Reads U B) (p : 0 < ‖B‖) : 0 < ‖U‖ := by
  apply norm_pos_iff.mpr
  intro h
  rw [h,Reads,inner_zero_left,mul_zero] at r
  exact p.not_ge r

theorem Reads.order (r : Reads U B) (u : ‖U‖ ≤ 1) (p : 0 < ‖B‖)
    (e : ‖Q-P-B‖ ≤ ‖B‖/10) : inner ℝ P U < inner ℝ Q U := by
  have v := (real_inner_le_norm (B-(Q-P)) U).trans
    (mul_le_of_le_one_right (norm_nonneg _) u)
  rw [inner_sub_left,inner_sub_left,real_inner_comm U B,norm_sub_rev] at v
  unfold Reads at r
  linarith only [v,e,r,p]

end
end Voronoi.BoxKeys
