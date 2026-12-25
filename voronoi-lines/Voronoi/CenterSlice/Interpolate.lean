import Voronoi.CenterSlice.Rays

/-!
# Joining the chord to its line by continuous interpolation
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

def ratio (U P Q : E) (s : ℝ) :=
  (s-inner ℝ Q U)/(inner ℝ P U-inner ℝ Q U)

def curve (U : E) (D : Site E) (X Q : E) (s : ℝ) :=
  if s ≤ inner ℝ (D.foot X) U
    then mix (D.foot X) Q (ratio U (D.foot X) Q s)
    else locate D U s

theorem weight (l : inner ℝ Q U < s) (p : s ≤ inner ℝ P U) :
    0 < ratio U P Q s ∧ ratio U P Q s ≤ 1 := by
  have pos := sub_pos.mpr (l.trans_le p)
  exact ⟨div_pos (sub_pos.mpr l) pos,(div_le_one pos).mpr (sub_le_sub p le_rfl)⟩

theorem middle (l : inner ℝ Q U < inner ℝ P U) (s : ℝ) :
    inner ℝ (mix P Q (ratio U P Q s)) U = s := by
  have d : ratio U P Q s*(inner ℝ P U-inner ℝ Q U) = s-inner ℝ Q U :=
    div_mul_cancel₀ _ (sub_pos.mpr l).ne'
  rw [dot_mix]
  linarith only [d]

theorem switch (l : inner ℝ Q U < inner ℝ (D.foot X) U) (dir : inner ℝ D.u U ≠ 0) :
    mix (D.foot X) Q (ratio U (D.foot X) Q (inner ℝ (D.foot X) U)) =
      locate D U (inner ℝ (D.foot X) U) := by
  rw [location _ dir,ratio,div_self (sub_pos.mpr l).ne',mix,one_smul,sub_self,zero_smul,add_zero]

theorem continuous (l : inner ℝ Q U < inner ℝ (D.foot X) U) (dir : inner ℝ D.u U ≠ 0) :
    Continuous (curve U D X Q) := by
  unfold curve
  refine Continuous.if_le ?_ (locate_continuous D U) continuous_id continuous_const ?_
  · unfold mix ratio
    fun_prop
  · intro s h
    change s = _ at h
    rw [h]
    exact switch l dir

theorem coordinate (l : inner ℝ Q U < inner ℝ (D.foot X) U) (dir : inner ℝ D.u U ≠ 0) (s) :
    inner ℝ (curve U D X Q s) U = s := by
  unfold curve
  split
  · exact middle l s
  exact at_location _ dir _

theorem terminal (l : inner ℝ Q U < inner ℝ (D.foot X) U) (dir : inner ℝ D.u U ≠ 0)
    (r : inner ℝ (D.foot X) U ≤ b) : curve U D X Q b = locate D U b := by
  unfold curve
  split
  · next le => rw [le.antisymm r]; exact switch l dir
  rfl

end
end Voronoi.CenterSlice
