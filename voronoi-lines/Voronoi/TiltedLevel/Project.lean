import Voronoi.TiltedLevel.Chord

/-!
# Two ways to exclude an intersection after vertical projection
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

theorem Support.above (p : Support A B i j f O L P X)
    (q : Support A B k l f O L Q Y) (pos : 0 < L)
    (d : i ≠ k) (g : j ≠ l) (e : chart f O P = chart f O Q) : up f O Q < up f O P := by
  have n := q.strict d.symm g.symm p.win
  have b := plane_change (L:=L) (a:=(A i).score X) (X:=X) e
  rw [p.atLevel] at b
  have r := pos_of_mul_pos_left (b ▸ (sub_pos.mpr n) :
    0 < 2*(up f O P-up f O Q)*(up f O X+L)) (by linarith only [pos,p.high])
  linarith only [r]

theorem Support.projected_ne (p : Support A B i j f O L P X)
    (q : Support A B k l f O L Q Y) (pos : 0 < L)
    (d : i ≠ k) (g : j ≠ l) : chart f O P ≠ chart f O Q :=
  fun e => (p.above q pos d g e).not_ge (q.above p pos d.symm g.symm e.symm).le

/-- Above the level, a point on any tested line in this vertical range
cannot obscure any of the paths. -/
theorem Support.outside (p : Support A B i j f O L P X)
    (pos : 0 < L) (lo : |up f O Q| ≤ L/4) (out : L^2 < lift f O L Q)
    (empty : plane f O L X ((A i).score X) Q ≤ lift f O L Q) :
    chart f O Q ≠ chart f O P := by
  intro e
  have h := lift_change (L:=L) e
  have strict : up f O P < up f O Q := by
    by_contra! r
    have non := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r)
      (show 0 ≤ up f O Q+up f O P+2*L by linarith only [(abs_le.mp lo).1,pos,r])
    linarith only [non,h,out,p.inside]
  have z := plane_change (L:=L) (a:=(A i).score X) (X:=X) e
  rw [p.atLevel] at z
  have sign : up f O P+up f O Q < 2*up f O X := by
    linarith only [strict,p.high,(abs_le.mp lo).2]
  linarith only [p.inside,h,z,empty,mul_pos (sub_pos.mpr strict) (sub_pos.mpr sign)]

theorem Support.off (p : Support A B i j f O L P X)
    (pos : 0 < L) (lo : |up f O Q| ≤ L/4) (out : L^2 < lift f O L Q)
    (line : ∃ t, Q = (A k).atStation t) : chart f O Q ≠ chart f O P := by
  obtain ⟨t,rfl⟩ := line
  exact p.outside pos lo out (plane_at _ _ _ _ _ (by rw [p.win.tie]; exact (top (CenterSlice.flip p.win)).right k))

end
end Voronoi.TiltedLevel
