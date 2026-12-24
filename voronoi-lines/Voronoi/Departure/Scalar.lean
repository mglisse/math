import Voronoi.Departure.Bounds

/-!
# Removing the squared error from a station comparison
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- P is the projected offset. D is the positive difference of
projected directions. -/
def lower (P s D r : ℝ) :=
  2*(P+s*D)+r*D^2/16 ≤ (|P|+|s| * D)/20

def upper (P s D r : ℝ) :=
  -2*(P+s*D) ≤ (|P|+|s| * D)/20+9*r*D^2

def reverse (P s D : ℝ) :=
  -2*(P+s*D) ≤ (|P|+|s| * D)/20

namespace Scalar
variable {P F W y : ℝ}

theorem left (pr : 0 < r) (pD : 0 < D)
    (w : W^2 ≤ r*(|P|+|s| * D)/100)
    (e : |F-(P+s*D)| ≤ (|P|+|s| * D)/100)
    (y₀ : r*D/4 ≤ y) (a : 2*r*F+y^2 ≤ W^2) : lower P s D r := by
  unfold lower
  apply le_of_mul_le_mul_left _ pr
  have g : (r*D/4)^2 ≤ y^2 := pow_le_pow_left₀ (by positivity) y₀ _
  linarith only [w,g,a,mul_le_mul_of_nonneg_left (abs_le.mp e).1 pr.le,sq_nonneg W]

theorem right (pr : 0 < r) (pD : 0 < D)
    (e : |F-(P+s*D)| ≤ (|P|+|s| * D)/100)
    (y₀ : r*D/4 ≤ y) (y₁ : y ≤ 3*r*D) (a : 0 ≤ 2*r*F+y^2) : upper P s D r := by
  have py : 0 ≤ y := (by positivity : 0 ≤ r*D/4).trans y₀
  have g : y^2 ≤ (3*r*D)^2 := pow_le_pow_left₀ py y₁ _
  unfold upper
  apply le_of_mul_le_mul_left _ pr
  linarith only [g,a,mul_le_mul_of_nonneg_left (abs_le.mp e).2 pr.le,
    mul_nonneg pr.le (add_nonneg (abs_nonneg P) (mul_nonneg (abs_nonneg s) pD.le))]

theorem back (pr : 0 < r)
    (w : W^2 ≤ r*(|P|+|s| * D)/100)
    (e : |F-(P+s*D)| ≤ (|P|+|s| * D)/100)
    (a : 2*r*(-F) ≤ W^2) : reverse P s D := by
  unfold reverse
  apply le_of_mul_le_mul_left _ pr
  linarith only [w,a,mul_le_mul_of_nonneg_left (abs_le.mp e).2 pr.le,sq_nonneg W]

theorem small (pr : 0 < r) (pD : 0 < D) (a : lower P s D r) :
    P ≤ 2*|s| * D := by
  unfold lower at a
  have h := mul_le_mul_of_nonneg_right (neg_le_abs s) pD.le
  have u := mul_nonneg (abs_nonneg s) pD.le
  rcases le_total 0 P with l|l
  · rw [abs_of_nonneg l] at a
    linarith only [a,h,u,mul_nonneg pr.le (sq_nonneg D)]
  · linarith only [l,u]

theorem large (pD : 0 < D) (a : reverse P s D) (neg : s ≤ 0) : -s*D ≤ 2*P := by
  unfold reverse at a
  rw [abs_of_nonpos neg] at a
  have h := mul_nonpos_of_nonpos_of_nonneg neg pD.le
  rcases le_total 0 P with l|l
  · rw [abs_of_nonneg l] at a
    linarith only [a,h]
  · rw [abs_of_nonpos l] at a
    linarith only [a,h,l]

theorem tie (pr : 0 < r) (pD : 0 < D) (a : lower P s D r) (b : upper P s D r) :
    |P| ≤ 10*(|s|+r*D)*D := by
  have h := mul_nonneg (abs_nonneg s) pD.le
  have g := mul_nonneg pr.le (sq_nonneg D)
  rcases le_total 0 P with l|l
  · rw [abs_of_nonneg l]
    linarith only [small pr pD a,h,g]
  · unfold upper at b
    rw [abs_of_nonpos l] at b ⊢
    linarith only [b,h,g,mul_le_mul_of_nonneg_right (le_abs_self s) pD.le]

theorem travel (pr : 0 < r) (pD : 0 < D) (a : lower P s D r)
    (p : |P| ≤ K*D) (q : -M ≤ s) (pm : 0 ≤ M) :
    |s| + r*D ≤ 100*(K+M) := by
  unfold lower at a
  have h := mul_le_mul_of_nonneg_right q pD.le
  have g := mul_nonneg pr.le (sq_nonneg D)
  apply le_of_mul_le_mul_right _ pD
  rcases le_total 0 s with l|l
  · rw [abs_of_nonneg l] at a ⊢
    linarith only [a,p,g,neg_le_abs P,abs_nonneg P,mul_nonneg pm pD.le,mul_nonneg l pD.le]
  · rw [abs_of_nonpos l] at a ⊢
    linarith only [a,p,h,neg_le_abs P,abs_nonneg P,mul_nonneg pm pD.le]

end Scalar

end
end Voronoi.Departure
