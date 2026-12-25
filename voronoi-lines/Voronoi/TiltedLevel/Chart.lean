import Voronoi.CenterSlice.Side
import Voronoi.Exponent.LiftedSlice

/-!
# Projecting parallel to the normal axis
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

def along (f : Frame E) (O P : E) := inner ℝ (P-O) f.e

def up (f : Frame E) (O P : E) := inner ℝ (P-O) f.N

def chart (f : Frame E) (O P : E) : ℂ := ⟨inner ℝ P f.T,along f O P⟩

theorem chart_continuous (f : Frame E) (O : E) : Continuous (chart f O) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun P => (inner ℝ P f.T,along f O P) by unfold along; fun_prop)

theorem along_bound (f : Frame E) (O P : E) : |along f O P| ≤ ‖P-O‖ := by
  simpa only [f.norme,mul_one] using abs_real_inner_le_norm (P-O) f.e

theorem up_bound (f : Frame E) (O P : E) : |up f O P| ≤ ‖P-O‖ := by
  simpa only [f.normN,mul_one] using abs_real_inner_le_norm (P-O) f.N

@[simp] theorem turn_along (f : Frame E) (O P : E) :
    along (turn f) O P = -along f O P := inner_neg_right ..

theorem turn_chart (f : Frame E) (O P : E) :
    chart (turn f) O P = star (chart f O P) := by
  apply Complex.ext
  · rfl
  exact turn_along ..

theorem turn_eq (e : chart f O P = chart f O Q) : chart (turn f) O P = chart (turn f) O Q := by
  rw [turn_chart,turn_chart,e]

theorem same (e : chart f O P = chart f O Q) :
    P-Q = (up f O P-up f O Q) • f.N := by
  have y : inner ℝ P f.T = inner ℝ Q f.T := congrArg Complex.re e
  have s : along f O P = along f O Q := congrArg Complex.im e
  have x : inner ℝ P f.e = inner ℝ Q f.e := by
    simpa [along,inner_sub_left] using s
  simpa only [inner_sub_left,x,y,sub_self,zero_smul,add_zero,zero_add,up,
    sub_sub_sub_cancel_right] using f.split (P-Q)

theorem inner_same (Y : E) (e : chart f O P = chart f O Q) :
    inner ℝ (Y-O) P-inner ℝ (Y-O) Q = (up f O P-up f O Q)*up f O Y := by
  rw [← inner_sub_right,same e,real_inner_smul_right]
  rfl

end
end Voronoi.TiltedLevel
