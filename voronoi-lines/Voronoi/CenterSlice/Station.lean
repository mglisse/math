import Voronoi.CenterSlice.Slide

/-!
# Reading the point on a line from one coordinate
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

def locate (D : Site E) (U : E) (s : ℝ) :=
  D.atStation ((s-inner ℝ D.p U)/inner ℝ D.u U)

theorem location (D : Site E) (dir : inner ℝ D.u U ≠ 0) (X : E) :
    locate D U (inner ℝ (D.foot X) U) = D.foot X := by
  unfold locate Site.foot
  congr 1
  apply (div_eq_iff dir).mpr
  rw [Site.atStation,inner_add_left,real_inner_smul_left]
  ring

theorem locate_continuous (D : Site E) (U : E) : Continuous (locate D U) := by
  unfold locate Site.atStation
  fun_prop

theorem at_location (D : Site E) (dir : inner ℝ D.u U ≠ 0) (s : ℝ) :
    inner ℝ (locate D U s) U = s := by
  rw [locate,Site.atStation,inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ dir]
  ring

def turn (f : Frame E) : Frame E where
  N := f.N
  T := f.T
  e := -f.e
  normN := f.normN
  normT := f.normT
  norme := by rw [norm_neg,f.norme]
  NT := f.NT
  Ne := by rw [inner_neg_right,f.Ne,neg_zero]
  Te := by rw [inner_neg_right,f.Te,neg_zero]
  split X := by rw [inner_neg_right,neg_smul,smul_neg,neg_neg]; exact f.split _

end
end Voronoi.CenterSlice
