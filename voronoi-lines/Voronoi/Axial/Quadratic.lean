import Voronoi.Axial.Determinant

/-!
# Quadratic regularity away from three monomial comparisons
-/

namespace Voronoi.Axial

open Exponent
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z V : E}
variable {U m n x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- Dominant monomials need only be identified up to a constant factor. -/
def Apart (x y : ℝ) := 10*|x| ≤ |y| ∨ 10*|y| ≤ |x|

theorem derivative (ab : Apart A B) (ac : Apart A C) (bc : Apart B C) :
    |B+2*C| ≤ 8*|A+B+C| := by
  have a : |A| ≤ |A+B+C| + |B| + |C| := by
    have d := abs_sub (A+B+C) C
    rw [add_sub_cancel_right] at d
    have e := abs_sub (A+B) B
    rw [add_sub_cancel_right] at e
    linarith only [d,e]
  have b : |B| ≤ |A+B+C| + |A| + |C| := by
    have d := abs_sub (A+B+C) C
    rw [add_sub_cancel_right] at d
    have e := abs_sub (A+B) A
    rw [add_sub_cancel_left] at e
    linarith only [d,e]
  have c : |C| ≤ |A+B+C| + |A| + |B| := by
    have d := abs_sub (A+B+C) (A+B)
    rw [add_sub_cancel_left] at d
    linarith only [d,abs_add_le A B]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases ab with h|h <;> rcases ac with i|i <;> rcases bc with j|j <;>
    linarith only [a,b,c,h,i,j,abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg (A+B+C)]

/-- Coefficients of the determinant in the viewing slope. -/
def first (f : Frame E) (p u q v : E) :=
  inner ℝ p f.N * inner ℝ v f.N - inner ℝ q f.N * inner ℝ u f.N

def linear (f : Frame E) (p u q v : E) :=
  inner ℝ p f.N * inner ℝ v f.T + inner ℝ p f.T * inner ℝ v f.N -
  inner ℝ q f.N * inner ℝ u f.T - inner ℝ q f.T * inner ℝ u f.N

def last (f : Frame E) (p u q v : E) :=
  inner ℝ p f.T * inner ℝ v f.T - inner ℝ q f.T * inner ℝ u f.T

theorem regular (pt : 0 < t)
    (ab : Apart (first f p u q v) (t*linear f p u q v))
    (ac : Apart (first f p u q v) (t^2*last f p u q v))
    (bc : Apart (t*linear f p u q v) (t^2*last f p u q v)) : Regular f t p u q v := by
  have d : det f t p u q v = first f p u q v + t*linear f p u q v + t^2*last f p u q v := by
    unfold det view first linear last
    ring
  have r : t * rate f t p u q v = t*linear f p u q v + 2*(t^2*last f p u q v) := by
    unfold rate view linear last
    ring
  unfold Regular
  rw [← abs_of_pos pt,← abs_mul,abs_of_pos pt,r,d]
  exact derivative ab ac bc

end
end Voronoi.Axial
