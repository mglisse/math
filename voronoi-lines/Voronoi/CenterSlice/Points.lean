import Voronoi.CenterSlice.Support

/-!
# The same inequality from the contact to the middle of a chord
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

def mix (P Q : E) (t : ℝ) := t • P + (1-t) • Q

theorem dot_mix (P Q U : E) (t : ℝ) :
    inner ℝ (mix P Q t) U = t*inner ℝ P U + (1-t)*inner ℝ Q U := by
  rw [mix,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem chord (w : Win A B i j X) (p : 0 < t) (u : t ≤ 1) :
    Supports A B i X (mix ((A i).foot X) ((B j).foot X) t) := by
  refine ⟨top w,?_⟩
  intro k Y h g
  have m := mul_lt_mul_of_pos_left ((top w).foot.strict h g) p
  have n := mul_le_mul_of_nonneg_left ((subgradient (B j) X Y).trans (g.right j)) (sub_nonneg.mpr u)
  rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [←w.tie] at n
  linarith only [m,n]

theorem Supports.separate (r : Supports A B i X P) (w : Supports A B k Y Q) (h : i ≠ k) :
    0 < inner ℝ (Y-X) (Q-P) := by
  have x := r.strict h w.best
  have y := w.strict h.symm r.best
  rw [inner_sub_right,inner_sub_left,inner_sub_left]
  rw [inner_sub_left] at x y
  linarith only [x,y]

end
end Voronoi.CenterSlice
