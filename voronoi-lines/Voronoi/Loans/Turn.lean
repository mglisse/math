import Voronoi.Strides.Sign

/-!
# The original observations bound a turn from above
-/

namespace Voronoi.Loans

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Strides

/-- The factor E can be a different power of the diameter to width ratio
at each observation. -/
theorem original (f : Strides.Predicts S b t i x e)
    (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : x ∈ j)
    (pos : 0 < t i) (h : 1 ≤ E) (motion : ‖S.Q j x-S.Q i x‖ ≤ 2000*(S.d i*E))
    (large : 10^19 * (t i*E^2) ≤ min (S.r i) (S.r j)*‖normal S i x-normal S j x‖) :
    value S (Angular.axes b e) j x < value S (Angular.axes b e) i x := by
  let D := 20000*(S.d i*E)
  let R := S.r j/(20000*E)^2
  have d := S.positive_d _ mi
  have ep : 0 < E := by linarith
  have pow : 1 ≤ E^2 := one_le_pow₀ h
  have l := mul_le_mul_of_nonneg_right (min_le_left (S.r i) (S.r j))
    (norm_nonneg (normal S i x-normal S j x))
  have g := mul_le_mul_of_nonneg_right (min_le_right (S.r i) (S.r j))
    (norm_nonneg (normal S i x-normal S j x))
  have t₀ : t i ≤ t i*E^2 := le_mul_of_one_le_right pos.le pow
  have q : Strides.Range S i j x D R :=
    ⟨mi,mx,mj,my,by unfold D; nlinarith only [d,h,mul_le_mul_of_nonneg_left h d.le],
      by unfold D; linarith only [motion],by unfold D R; field_simp⟩
  have m : Large (S.r i) R (t i) ‖normal S i x-normal S j x‖ := by
    refine .inr ⟨by linarith only [pos,large,t₀,l],?_⟩
    unfold R
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [large,g,mul_nonneg pos.le (sq_nonneg E)]
  exact (f q m).strict (S.positive_r _ mi) pos

theorem upper (f : Strides.Predicts S b t i x e) (g : Strides.Predicts S b t j x e)
    (mi : i ∈ S.M) (mx : x ∈ i) (mj : j ∈ S.M) (my : x ∈ j)
    (pos : 0 < t i) (pos' : 0 < t j) (h : 1 ≤ E) (h' : 1 ≤ H)
    (motion : ‖S.Q j x-S.Q i x‖ ≤ 2000*min (S.d i*E) (S.d j*H)) :
    min (S.r i) (S.r j)*‖normal S i x-normal S j x‖ <
      10^19 * max (t i*E^2) (t j*H^2) := by
  by_contra! p
  have l := original f mi mx mj my pos h
    (motion.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans p)
  rw [norm_sub_rev,min_comm (S.r i)] at p
  rw [norm_sub_rev] at motion
  exact l.not_ge (original g mj my mi mx pos' h'
    (motion.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)))
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans p)).le

end
end Voronoi.Loans
