import Voronoi.Departure.Tie

/-!
# Extrapolation when the permitted travel grows with slope
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- The travel multiplier can stay constant or grow at least as fast
as the slope. The test only needs one alternative on each triple. -/
def Growth (g : ℝ → ℝ) :=
  ∀ ⦃s t y : ℝ⦄, 0 < s → s ≤ t → t ≤ y →
    (g s = g t ∧ g y = g t) ∨ t*g s ≤ s*g t

theorem steady (A : ℝ) : Growth (fun _ => A) := by
  intro _ _ _ _ _ _
  exact .inl ⟨rfl,rfl⟩

theorem rising (A : ℝ) : Growth (fun t => t/A) := by
  intro _ _ _ _ _ _
  exact .inr (by dsimp only; apply le_of_eq; ring)

theorem view_abs_le (p : E) (f : Frame E) (pt : 0 ≤ t) :
    |view f t p| ≤ |inner ℝ p f.N| + t * |inner ℝ p f.T| := by
  simpa only [abs_mul,abs_of_nonneg pt] using abs_add_le (inner ℝ p f.N) (t*inner ℝ p f.T)

theorem forward (l : s ≤ t) (ps : 0 < s) (h : f.Stable p s) :
    s * |view f t p| ≤ 2*t * |view f s p| := by
  change _ ≤ 2 * |view f s p| at h
  have pt := ps.le.trans l
  linarith only [mul_le_mul_of_nonneg_left h pt,
    mul_le_mul_of_nonneg_left (view_abs_le p f pt) ps.le,
    mul_le_mul_of_nonneg_right l (abs_nonneg (inner ℝ p f.N))]

theorem backward (l : s ≤ t) (ps : 0 < s) (h : f.Stable p t) :
    |view f s p| ≤ 2 * |view f t p| := by
  change _ ≤ 2 * |view f t p| at h
  exact (view_abs_le p f ps.le).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right l (abs_nonneg _))).trans h)

/-- The offset projection grows at most linearly, while the
direction projection can decrease by at most a factor two. -/
theorem extrapolate (l : s ≤ t) (ps : 0 < s) (h : f.Stable p s) (d : f.Stable u t)
    (start : |view f s p| ≤ A * view f s u) (pa : 0 ≤ A) (pt : 0 < view f t u)
    (rate : t*A ≤ s*B) :
    |view f t p| ≤ 4*B * view f t u := by
  have q := backward l ps d
  rw [abs_of_pos pt] at q
  have r := (le_abs_self _).trans q
  have v := start.trans (mul_le_mul_of_nonneg_left r pa)
  apply le_of_mul_le_mul_left _ ps
  linarith only [forward l ps h,
    mul_le_mul_of_nonneg_left v (ps.le.trans l),mul_le_mul_of_nonneg_right rate pt.le]

end
end Voronoi.Departure
