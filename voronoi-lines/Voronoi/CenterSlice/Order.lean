import Voronoi.CenterSlice.Trace

/-!
# Comparing the order on the common line with the order of the centers
-/

namespace Voronoi.CenterSlice

open Finset Exponent Exponent.Mixed
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H : ℝ} {D : Site E}

variable {p q : ℝ → E}

theorem Trace.order (x : Trace A B i f X a b H p) (y : Trace A B k f Y a b H q)
    (d : i ≠ k) (s : a ≤ b) :
    0 < (inner ℝ Y f.T-inner ℝ X f.T)*
      (inner ℝ (locate (A k) f.e b) f.T-inner ℝ (locate (A i) f.e b) f.T) := by
  let u := inner ℝ Y f.T-inner ℝ X f.T
  let g (t : ℝ) := u*(inner ℝ (q t) f.T-inner ℝ (p t) f.T)
  have c : Continuous g := continuous_const.mul
    ((y.cont.inner continuous_const).sub (x.cont.inner continuous_const))
  have start : 0 < g a :=
    x.start.ordered y.start d (x.level.trans y.level.symm) ((x.coord a).trans (y.coord a).symm)
  rw [←x.stop,←y.stop]
  change 0 < g b
  by_contra! h
  obtain ⟨t,m,z⟩ := intermediate_value_Icc' s c.continuousOn (show 0 ∈ Set.Icc (g b) (g a)
    from ⟨h,start.le⟩)
  obtain ⟨R,l,r⟩ := x.inside _ m
  obtain ⟨S,h,w⟩ := y.inside _ m
  have n := r.distinct w d (l.trans h.symm) ((x.coord t).trans (y.coord t).symm)
  exact (mul_ne_zero (left_ne_zero_of_mul start.ne') (sub_ne_zero.mpr n.symm)) z

end
end Voronoi.CenterSlice
