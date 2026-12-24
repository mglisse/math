import Voronoi.Nesting.Linear

/-!
# The chord length divided by the radius is almost nondecreasing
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

/-- With one side chosen at the common line, the divided chord length
is the slope of a lower supporting affine function. -/
theorem order (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o) :
    (S.r j - S.r i)*(rate S i x y - rate S j x v) ≤
      loss S i x y B + loss S j x v B := by
  obtain ⟨l,r⟩ := bracket p q t u
  rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at l r
  change S.r j * rate S i x y - length S i x y - loss S i x y B ≤ _ at l
  change _ ≤ length S j x v - S.r i * rate S j x v + loss S j x v B at r
  linarith only [rate_mul p.start.hit,rate_mul q.start.hit,l,r]

/-- A factor two on radii already suffices for a relative estimate. -/
theorem compare (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o)
    (e : 0 ≤ ε) (r : 2*S.r i ≤ S.r j)
    (w : loss S i x y B ≤ ε*length S i x y) (z : loss S j x v B ≤ ε*length S j x v) :
    (1-ε)*rate S i x y ≤ (1+2*ε)*rate S j x v := by
  have d := S.positive_r _ p.start.hit.mem
  have a := mul_le_mul_of_nonneg_right r (mul_nonneg e (rate_pos p.start.hit).le)
  have b := mul_le_mul_of_nonneg_right r (mul_nonneg e (rate_pos q.start.hit).le)
  rw [← rate_mul p.start.hit] at w
  rw [← rate_mul q.start.hit] at z
  apply le_of_mul_le_mul_left _ (show 0 < S.r j-S.r i by linarith only [r,d])
  linarith only [a,b,order p q t u,w,z]

/-- The signed travel is bounded above in units of the new length
and below in units of the old length. -/
theorem travel (p : Pair S a i j x y v D B) (q : Pair S a j i x v y D B)
    (t : Predict S i x y o) (u : Predict S j x v o)
    (r : 100*S.r i ≤ S.r j)
    (w : 100*loss S i x y B ≤ length S i x y)
    (z : 100*loss S j x v B ≤ length S j x v) :
    40*length S i x y ≤ Travel.orient o (Travel.step S i j x) ∧
    100*Travel.orient o (Travel.step S i j x) ≤ 51*length S j x v := by
  obtain ⟨l,g⟩ := bracket p q t u
  have m := S.positive_r _ p.start.hit.mem
  have n := S.positive_r _ q.start.hit.mem
  constructor
  · have f := (le_div_iff₀ m).mpr r
    linarith only [mul_le_mul_of_nonneg_right f (length_pos p.start.hit).le,
      length_pos p.start.hit,w,l]
  have h := mul_pos (div_pos m n) (length_pos q.start.hit)
  linarith only [z,g,h,length_pos q.start.hit]

end
end Voronoi.Nesting
