import Voronoi.Barriers.End

/-!
# Transferring thinness and speed to another observation of the same chord
-/

namespace Voronoi.Barriers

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
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}

namespace End
variable (p : End S a i x y D B f o o') (q : End S a j x y D B f o o')
include p q

theorem tracking (m : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : S.r j ≤ S.r i) :
    2*(‖motion S i j x y‖ + ‖deviation S i j x y‖) ≤ length S j x y := by
  have g := p.track q.toView p.caps p.sign q.sign m r
    (H:=Powers.width S j x y) (.inr le_rfl)
  have w : 0 ≤ Powers.width S j x y := (norm_nonneg _).trans (le_max_left ..)
  have h := pow_le_pow_right₀ p.one (show 3 ≤ 4 by decide)
  linarith only [g,q.thin,mul_le_mul_of_nonneg_right h w,
    mul_nonneg (pow_nonneg (zero_le_one.trans p.one) 3) w]

theorem speed (m : 10*‖S.Q j x-S.Q i x‖ ≤ D) :
    S.r i*length S j x y ≤ 2*S.r j*length S i x y := by
  rcases le_total (S.r j) (S.r i) with r|r
  · have g := p.tracking q m r
    rw [deviation,ratio_vector p.hit] at g
    have d := norm_sub_norm_le (S.Q j y-S.Q j x)
      ((S.r j/S.r i) • (S.Q i y-S.Q i x))
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (S.positive_r _ q.hit.mem).le
      (S.positive_r _ p.hit.mem).le),norm_sub_rev (S.Q j y-S.Q j x)] at d
    have w : length S j x y ≤ 2*((S.r j/S.r i)*length S i x y) := by
      unfold ShortPairs.length at g ⊢
      linarith only [d,g,norm_nonneg (motion S i j x y)]
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (S.positive_r _ p.hit.mem)] at w
    linarith only [w]
  rw [norm_sub_rev] at m
  have g := q.tracking p m r
  rw [deviation,ratio_vector q.hit] at g
  have d := norm_sub_norm_le ((S.r i/S.r j) • (S.Q j y-S.Q j x)) (S.Q i y-S.Q i x)
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (S.positive_r _ p.hit.mem).le
    (S.positive_r _ q.hit.mem).le)] at d
  have w : (S.r i/S.r j)*length S j x y ≤ 2*length S i x y := by
    unfold ShortPairs.length at g ⊢
    linarith only [d,g,norm_nonneg (motion S j i x y),norm_nonneg (S.Q i y-S.Q i x)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (S.positive_r _ q.hit.mem)] at w
  linarith only [w]

end End

theorem Root.transfer (p : Root S a i x y D B f o o')
    (q : View S a j x y D B) (sign : Sign S a f j x o) (way : Rungs.Predict S j x y o')
    (d : 10*‖S.Q j x-S.Q i x‖ ≤ D) : End S a j x y D B f o o' := by
  refine ⟨q,p.caps,sign,way,?_⟩
  have e := p.width_le q (by linarith only [d,p.pos])
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le p.one)
  have b := p.one
  have h : 0 ≤ B^6*Powers.width S i x y := mul_nonneg (by positivity)
    ((norm_nonneg _).trans (le_max_left ..))
  linarith only [p.tiny,p.upper,q.reach,h,
    mul_le_mul_of_nonneg_left e (show 0 ≤ B^5 by positivity)]

end
end Voronoi.Barriers
