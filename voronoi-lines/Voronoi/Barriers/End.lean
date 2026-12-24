import Voronoi.Barriers.Exclude
import Voronoi.Nesting.Order

/-!
# A thin chord and the sign at its first end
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

structure End (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (D B : ℝ) (f : Frame R3) (o o' : Bool) : Prop
    extends View S a i x y D B where
  caps : Caps S f
  sign : Sign S a f i x o
  way : Rungs.Predict S i x y o'
  thin : 10^17*B^4*Powers.width S i x y ≤ length S i x y

structure Root (S : Sample R3 χ) (a : Finset S.label → ℝ)
    (i : Finset S.label) (x y : S.label) (D B : ℝ) (f : Frame R3) (o o' : Bool) : Prop
    extends End S a i x y D B f o o' where
  tiny : 10^20*B^6*Powers.width S i x y ≤ length S i x y

namespace End
variable (p : End S a i x y D B f o o') (q : End S a j x v D B f o o')
include p

theorem small : 10^13*B^2*Powers.width S i x y ≤ length S i x y := by
  have g : B^2 ≤ B^4 := pow_le_pow_right₀ p.one (by decide)
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  linarith only [mul_le_mul_of_nonneg_right g w,p.thin,mul_nonneg (sq_nonneg B) w]

theorem error : 100*Nesting.loss S i x y B ≤ length S i x y := by
  unfold Nesting.loss
  linarith only [p.thin]

theorem narrow : 10^17*B^2*Powers.width S i x y ≤ D := by
  have g : B^2 ≤ B^4 := pow_le_pow_right₀ p.one (by decide)
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  linarith only [mul_le_mul_of_nonneg_right g w,p.thin,p.upper]

theorem tilt : ‖(S.L x).u-(S.L y).u‖ ≤ 1 := by
  linarith only [p.caps.apart p.hit.mem p.hit.left p.hit.right]

include q
theorem pair (h : 10*‖S.Q j x-S.Q i x‖ ≤ D) : Rungs.Pair S a i j x y v D B :=
  ⟨p.toView,q.toView,h,⟨_,_,p.caps,p.sign,q.sign⟩,p.tilt,p.small⟩

theorem rate (h : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : 2*S.r i ≤ S.r j) :
    S.r j * length S i x y ≤ 2*S.r i * length S j x v := by
  have h' := h
  rw [norm_sub_rev] at h'
  have e := Nesting.compare (p.pair q h) (q.pair p h') p.way q.way (ε:=1/100)
    (by norm_num) r (by linarith only [p.error]) (by linarith only [q.error])
  have g : ShortPairs.rate S i x y ≤ 2*ShortPairs.rate S j x v := by
    linarith only [e,rate_pos q.hit]
  unfold ShortPairs.rate at g
  rw [← mul_div_assoc,div_le_div_iff₀ (S.positive_r _ p.hit.mem) (S.positive_r _ q.hit.mem)] at g
  linarith only [g]

theorem shift (h : 10*‖S.Q j x-S.Q i x‖ ≤ D) (r : 100*S.r i ≤ S.r j) :
    ‖S.Q j x-S.Q i x‖ ≤ length S j x v := by
  have h' := h
  rw [norm_sub_rev] at h'
  obtain ⟨a,b⟩ := Nesting.travel (p.pair q h) (q.pair p h') p.way q.way r p.error q.error
  rw [Travel.length]
  unfold Travel.orient at a b
  cases o' <;> simp only [Bool.false_eq_true,if_false,if_true] at a b <;> apply abs_le.mpr <;> constructor <;>
    linarith only [a,b,length_pos p.hit,length_pos q.hit]

end End

end
end Voronoi.Barriers
