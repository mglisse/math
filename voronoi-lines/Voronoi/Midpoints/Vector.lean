import Voronoi.Midpoints.Bound
import Voronoi.Powers.Links

/-!
# A contact chord divided by the radius, with its sign preserved
-/

namespace Voronoi.Midpoints

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}

theorem gap_dot (orth : inner ℝ U Z = 0) : |inner ℝ V Z| ≤ Bundle.gap U V*‖Z‖ := by
  rw [Bundle.gap,min_mul_of_nonneg _ _ (norm_nonneg _)]
  refine le_min ?_ ?_
  · have h := abs_real_inner_le_norm (U-V) Z
    rwa [inner_sub_left,orth,zero_sub,abs_neg,← dist_eq_norm] at h
  have h := abs_real_inner_le_norm (U- -V) Z
  rwa [inner_sub_left,orth,inner_neg_left,zero_sub,neg_neg,← dist_eq_norm] at h

def deviation (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) :=
  S.r j • (normal S i x-normal S i y) - (S.Q j y-S.Q j x)

theorem axial (i : Finset S.label) (f : S.Hit j x y) :
    |inner ℝ (S.L y).u (deviation S i j x y)| ≤
      S.r j*angle S i j x*Bundle.gap (S.L x).u (S.L y).u := by
  have h : inner ℝ (S.L x).u (normal S i x-normal S j x) = 0 := by
    rw [inner_sub_right,normal_orth,normal_orth,sub_zero]
  have z := gap_dot (V:=(S.L y).u) h
  rw [deviation,← chord_vector f.mem,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,inner_sub_right,inner_sub_right,normal_orth,normal_orth,
    sub_zero,sub_zero,← mul_sub,← inner_sub_right,abs_mul,abs_of_pos (S.positive_r _ f.mem)]
  rw [mul_assoc,mul_comm (angle S i j x)]
  exact mul_le_mul_of_nonneg_left z (S.positive_r _ f.mem).le

theorem ratio_vector (e : S.Hit i x y) (j : Finset S.label) :
    S.r j • (normal S i x-normal S i y) =
      (S.r j/S.r i) • (S.Q i y-S.Q i x) := by
  rw [← chord_vector e.mem,smul_smul,div_mul_cancel₀ _ (S.positive_r _ e.mem).ne']

theorem orthogonal (e : S.Hit i x y) (f : S.Hit j x y) (r : S.r j ≤ S.r i)
    (wi : Powers.width S i x y ≤ H) (wj : Powers.width S j x y ≤ H) :
    ‖Height.h (S.L y).u (deviation S i j x y)‖ ≤ 2*H := by
  have p := S.positive_r _ e.mem
  have q := S.positive_r _ f.mem
  rw [deviation,ratio_vector e,map_sub,map_smul,← neg_sub (S.Q i x) (S.Q i y),← neg_sub (S.Q j x) (S.Q j y),
    map_neg,map_neg,Stations.projected S i,Stations.projected S j,two_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one p).mpr r)).trans
      ((le_max_right ..).trans wi)
  rw [norm_neg]
  exact (le_max_right ..).trans wj

theorem difference (e : S.Hit i x y) (f : S.Hit j x y) (r : S.r j ≤ S.r i)
    (wi : Powers.width S i x y ≤ H) (wj : Powers.width S j x y ≤ H) :
    ‖deviation S i j x y‖ ≤ 2*H + S.r j*angle S i j x*Bundle.gap (S.L x).u (S.L y).u :=
  (span (S.L y).unit _).trans (add_le_add (orthogonal e f r wi wj) (axial i f))

end
end Voronoi.Midpoints
