import Voronoi.Nesting.Cost

/-!
# A uniform bound on the loss from the tilted line
-/

namespace Voronoi.Nesting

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
variable {f : Frame R3} {s₁ : Bool}
open Midpoints
variable {o : Bool}
open Rungs
variable {b₁ s₀ w ρ₀ : ℝ}

theorem pay (b : 1 ≤ B) (w : 0 ≤ H) (l : H ≤ L) (c : |b₁| ≤ L) (q : 0 < ρ₀)
    (low : 1 ≤ 64*B*ρ₀) (e : 0 ≤ E) (small : E ≤ 5*B*H)
    (a : E + ρ₀*|b₁| * σ ≤ 300*B*H) (t : 0 ≤ T) (turn : T ≤ 10^10*B^3*L) :
    E^2/ρ₀ + 2*|b₁| * E + 2*T*(E + ρ₀*|b₁| * σ) ≤ 10^14*B^4*H*L := by
  have p := zero_lt_one.trans_le b
  have r := w.trans l
  have ee : E^2/ρ₀ ≤ 1600*B^3*H*L := by
    rw [div_le_iff₀ q,sq]
    have z := mul_le_mul small (small.trans (mul_le_mul_of_nonneg_left l
      (mul_pos (by norm_num) p).le)) e (by positivity)
    linarith only [z,mul_le_mul_of_nonneg_right low
      (show 0 ≤ B^2*H*L by positivity)]
  have et : T*(E + ρ₀*|b₁| * σ) ≤ 10^10*B^3*L*(300*B*H) :=
    (mul_le_mul_of_nonneg_left a t).trans (mul_le_mul_of_nonneg_right turn (by positivity))
  have g : B^3 ≤ B^4 := pow_le_pow_right₀ b (by decide)
  have f : B ≤ B^4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ b (show 1 ≤ 4 by decide))
  linarith only [ee,et,mul_le_mul c small e r,
    mul_le_mul_of_nonneg_right g (mul_nonneg w r),mul_le_mul_of_nonneg_right f (mul_nonneg w r),
    show 0 ≤ B^4*H*L by positivity]

theorem margin (p : Pair S a i j x y v D B) (h : S.r i ≤ 64*B*S.r j) :
    2*Travel.step S i j x*along S i x y + (S.r j/S.r i-1)*(along S i x y)^2 ≤
      10^14*B^4*Powers.width S i x y*length S i x y := by
  have r := S.positive_r _ p.start.hit.mem
  have q := div_pos (S.positive_r _ p.finish.hit.mem) r
  have w : 0 ≤ Powers.width S i x y := (norm_nonneg _).trans (le_max_left ..)
  apply (station p.start.hit p.finish.hit.mem p.finish.hit.left q
    (div_mul_cancel₀ _ r.ne')).trans
  rw [mul_assoc 2 (S.r i) (angle S i j x)]
  exact pay p.start.one w (by linarith only [w,p.width]) (short S i x y)
    q (range_low p h) (norm_nonneg _) (slip_cost p) (test_cost p q (range_high p))
    (mul_nonneg r.le (norm_nonneg _)) (change p h)

theorem direction (l : Travel.orient o b₁ ≤ 0) :
    s*b₁ = -(Travel.orient o s * |b₁|) := by
  cases o
  · change -b₁ ≤ 0 at l
    rw [abs_of_nonneg (neg_nonpos.mp l)]
    change s*b₁ = -(-s*b₁)
    ring
  change b₁ ≤ 0 at l
  rw [abs_of_nonpos l]
  change s*b₁ = -(s * -b₁)
  ring

end
end Voronoi.Nesting
