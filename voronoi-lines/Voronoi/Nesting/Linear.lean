import Voronoi.Nesting.Margin

/-!
# An affine lower bound for station as a function of radius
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

theorem signed (b : 1 ≤ B) (w : 0 ≤ H) (l : 0 < L)
    (c : |b₁| ≤ L) (near : L ≤ |b₁|+H) (d : L ≤ 3*|b₁|) (h : ρ₀ ≤ 64*B)
    (t : Travel.orient o b₁ ≤ 0)
    (z : 2*s*b₁ + (ρ₀-1)*b₁^2 ≤ 10^14*B^4*H*L) :
    (ρ₀-1)*L ≤ 2*Travel.orient o s + 10^15*B^4*H := by
  have p := zero_lt_one.trans_le b
  have m : (ρ₀-1)*(L-|b₁|) ≤ 64*B*H :=
    mul_le_mul (by linarith only [h]) (by linarith only [near])
      (sub_nonneg.mpr c) (by positivity)
  have f : B ≤ B^4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ b (show 1 ≤ 4 by decide))
  rw [mul_assoc 2,direction t,← sq_abs b₁] at z
  apply le_of_mul_le_mul_right _ (show 0 < |b₁| by linarith only [l,d])
  linarith only [z,mul_le_mul_of_nonneg_right m (abs_nonneg b₁),
    mul_le_mul_of_nonneg_left d (show 0 ≤ B^4*H by positivity),
    mul_le_mul_of_nonneg_right f (show 0 ≤ H*|b₁| by positivity),
    show 0 ≤ B^4*H*|b₁| by positivity]

def loss (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) (B : ℝ) :=
  10^15*B^4*Powers.width S i x y

/-- Only one of the two marks must have a very thin chord at x, provided
the radius does not decrease by more than the given factor. -/
theorem lower (p : Pair S a i j x y v D B) (h : S.r i ≤ 64*B*S.r j)
    (t : Predict S i x y o) :
    (S.r j/S.r i-1)*length S i x y ≤
      2*Travel.orient o (Travel.step S i j x) + loss S i x y B :=
  signed p.start.one ((norm_nonneg _).trans (le_max_left ..)) (length_pos p.start.hit)
    (short S i x y) (lost S i x y) p.along (range_high p) t (margin p h)

theorem swap (S : Sample R3 χ) (i j : Finset S.label) (x : S.label) (o : Bool) :
    Travel.orient o (Travel.step S j i x) = -Travel.orient o (Travel.step S i j x) := by
  unfold Travel.step Travel.orient
  split <;> ring

/-- When both chords point to the same side, the two affine bounds
enclose the signed displacement even if the partner changes. -/
theorem bracket (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o) :
    (S.r j/S.r i-1)*length S i x y - loss S i x y B ≤
      2*Travel.orient o (Travel.step S i j x) ∧
    2*Travel.orient o (Travel.step S i j x) ≤
      (1-S.r i/S.r j)*length S j x v + loss S j x v B := by
  have g := lower q p.bound u
  rw [swap S i j] at g
  constructor
  · linarith only [lower p q.bound t]
  linarith only [g]

end
end Voronoi.Nesting
