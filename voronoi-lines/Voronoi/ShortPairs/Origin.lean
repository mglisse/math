import Voronoi.ShortPairs.Four
import Voronoi.Chords.Long

/-!
# Comparing original widths to the relative offsets after choosing an origin
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths

theorem arm_shift (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :
    |Chords.arm S x y - ‖side S i y x‖| ≤ Chords.slope S x y * ‖S.Q i x‖ := by
  let A := S.L y
  let B := S.L x
  have t : dist (B.foot 0) (B.foot (S.X i)) ≤ ‖S.Q i x‖ :=
    (Visits.closer B 0 (S.X i)).trans_eq (dist_zero_left _)
  have f : B.foot 0 = B.p := by simp [Site.foot,Site.station,Site.atStation]
  have z : Chords.arm S x y = ‖A.residual (B.foot 0)‖ := by
    rw [f]
    exact norm_sub_rev _ _
  have g : Bundle.gap A.u B.u * dist (B.foot 0) (B.foot (S.X i)) ≤
      Chords.slope S x y * ‖S.Q i x‖ :=
    mul_le_mul Bundle.gap_le t dist_nonneg (norm_nonneg _)
  rw [z]
  change |‖A.residual (B.foot 0)‖-‖A.residual (B.foot (S.X i))‖| ≤ _
  have l := Visits.shift A B 0 (S.X i)
  have r := Visits.shift A B (S.X i) 0
  rw [dist_comm] at r
  exact abs_le.mpr ⟨by linarith only [g,r],by linarith only [g,l]⟩

theorem origin_width (p : Setup S a t K) (e : S.Hit i x y) (u : ‖S.Q i x‖ ≤ S.d i) :
    Chords.width S x y ≤ 17*(a i*S.d i) := by
  have b : Chords.slope S x y ≤ 8*a i := p.tilt i e.mem y e.right x e.left
  have l := (abs_le.mp (Chords.leg_near S x y)).1
  have r := (abs_le.mp (arm_shift S i x y)).2
  have v := ((S.L x).sizes (S.X i)).1.trans u
  linarith only [l,r,p.band_top e.mem e.right e.left,
    mul_le_mul b v (norm_nonneg _) (mul_pos (by norm_num) (p.pa i e.mem)).le,
    mul_le_mul b u (norm_nonneg _) (mul_pos (by norm_num) (p.pa i e.mem)).le]

end
end Voronoi.ShortPairs
