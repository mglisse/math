import Voronoi.ShortPairs.Lower

/-!
# What a large change of radius requires of the short partners
-/

namespace Voronoi.ShortPairs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t h w g : Finset S.label → ℝ}
open Breadth Paths

/-- The factor 100 leaves room for the two different length scales
of the chord and of the other mark. -/
theorem incompatible (p : 0 < L) (q : 0 < H) (u : 0 ≤ s)
    (w : 0 ≤ C) (b : 0 < K) (l : 0 < d)
    (small : 100*K*s ≤ d) (cap : d ≤ L)
    (lower : L^2 ≤ 4*r*C*T) (upper : r*H*T ≤ 64*s^2)
    (width : d*C ≤ 19*K^2*L*H) : False := by
  have a : d*H*L^2 ≤ 256*d*C*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left lower (mul_pos l q).le,
      mul_le_mul_of_nonneg_left upper (mul_nonneg l.le w)]
  have t : d*H*L^2 ≤ 256*(19*K^2*L*H)*s^2 := by
    linarith only [a,mul_le_mul_of_nonneg_right width (sq_nonneg s)]
  have g : (100*K*s)^2 ≤ d*L :=
    (pow_le_pow_left₀ (by positivity) small 2).trans (by rw [sq]; gcongr)
  linarith only [t,mul_le_mul_of_nonneg_left g (mul_pos p q).le,
    mul_pos (mul_pos l q) (pow_pos p 2)]

/-- Use a common width measured in units of the smaller length. -/
theorem scaled (q : 0 ≤ L) (k : 1 ≤ K) (c : d ≤ L)
    (u : 0 ≤ C) (a : C ≤ K*H) (v : d*C ≤ 19*K^2*L*T) :
    d*C ≤ 19*K^2*L*min H T := by
  rcases le_total H T with y|y
  · rw [min_eq_left y]
    have h : 0 ≤ H := nonneg_of_mul_nonneg_right (u.trans a) (by linarith)
    have z : K ≤ 19*K^2 := by nlinarith
    exact (mul_le_mul c a u q).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z h) q).trans_eq (by ring))
  rw [min_eq_right y]
  exact v

theorem scale_long (u : d ≤ L) (v : d ≤ D) (s₀ : s ≤ L) (x : 0 ≤ d)
    (y : 0 ≤ L) (p : 0 ≤ A) (b : 1 ≤ K) (z : A*D ≤ K*T)
    (f : C ≤ A*(7*D+6*L+6*s)) (t : 0 ≤ T) : d*C ≤ 19*K^2*L*T := by
  have a : d*C ≤ 19*L*(A*D) := by
    have e : d*(7*D+6*L+6*s) ≤ 19*L*D := by
      have n := x.trans v
      linarith only [mul_le_mul_of_nonneg_right u n,mul_le_mul_of_nonneg_right v y,
        mul_le_mul_of_nonneg_left s₀ x]
    linarith only [mul_le_mul_of_nonneg_left e p,mul_le_mul_of_nonneg_left f x]
  have h : K ≤ K^2 := by nlinarith
  linarith only [a,mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_right h t)) y]

theorem scale_short (c : d ≤ L) (s₀ : s ≤ D) (b : 1 ≤ K)
    (p : 0 ≤ A) (x : 0 ≤ C) (y : 0 ≤ L) (z : A*D ≤ K*T)
    (w : C ≤ K*H) (r : H ≤ A*(7*D+6*B+6*s)) (t : B ≤ s) :
    d*C ≤ 19*K^2*L*T := by
  have m : H ≤ 19*(K*T) := by
    linarith only [r,z,mul_le_mul_of_nonneg_left s₀ p,mul_le_mul_of_nonneg_left t p]
  have k : C ≤ 19*K^2*T := by
    linarith only [w,mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ K)]
  exact (mul_le_mul c k x y).trans_eq (by ring)

end
end Voronoi.ShortPairs
