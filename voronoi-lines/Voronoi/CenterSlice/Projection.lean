import Voronoi.CenterSlice.Points

/-!
# Strict order at any fixed station in a slice of the centers
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

theorem projected (d : inner ℝ X f.N = inner ℝ Y f.N) (t : inner ℝ P f.e = inner ℝ Q f.e) :
    inner ℝ (Y-X) (Q-P) =
      (inner ℝ Y f.T-inner ℝ X f.T)*(inner ℝ Q f.T-inner ℝ P f.T) := by
  conv_lhs => lhs; rw [f.split (Y-X)]
  simp only [inner_add_left,real_inner_smul_left,inner_sub_left,inner_sub_right,
    real_inner_comm Q f.e,real_inner_comm P f.e,real_inner_comm Q f.T,real_inner_comm P f.T,
    d,t,sub_self,zero_mul,zero_add]
  ring

theorem Supports.ordered (r : Supports A B i X P) (w : Supports A B k Y Q) (h : i ≠ k)
    (d : inner ℝ X f.N = inner ℝ Y f.N) (t : inner ℝ P f.e = inner ℝ Q f.e) :
    0 < (inner ℝ Y f.T-inner ℝ X f.T)*(inner ℝ Q f.T-inner ℝ P f.T) :=
  (r.separate w h).trans_eq (projected d t)

theorem Supports.distinct (r : Supports A B i X P) (w : Supports A B k Y Q) (h : i ≠ k)
    (d : inner ℝ X f.N = inner ℝ Y f.N) (t : inner ℝ P f.e = inner ℝ Q f.e) :
    inner ℝ P f.T ≠ inner ℝ Q f.T := by
  intro g
  have b := r.ordered w h d t
  rw [g,sub_self,mul_zero] at b
  exact lt_irrefl _ b

end
end Voronoi.CenterSlice
