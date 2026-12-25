import Voronoi.SideRails.Continue

/-!
# Two terminals on different lines have distinct projections
-/

namespace Voronoi.SideRails

open Finset Exponent Exponent.Mixed CenterSlice TiltedLevel
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}
variable {F : Site E}

structure End (A : α → Site E) (B : β → Site E) (i : α) (j : β) (f : Frame E) (O : E) (L : ℝ) where
  X : E
  Z : E
  pos : 0 < L
  win : Win A B i j X
  beam : Beam f O X ((A i).foot X)
  early : Beam f O Z ((A i).foot Z)
  before : along f O ((A i).foot Z) ≤ L/100
  meet : lift f O L ((A i).foot X) = L^2

namespace End

variable (p : End A B i j f O L) (q : End A B k l f O L)

def tip := (A i).foot p.X
def base := along f O p.tip

theorem limits : L/4 < p.base ∧ p.base < 2*L ∧ |up f O p.tip| ≤ L/100 :=
  p.beam.band p.pos p.meet

theorem early_lt : along f O ((A i).foot p.Z) < p.base := by
  linarith only [p.before,p.limits.1,p.pos]

include p in
theorem dir : inner ℝ (A i).u f.e ≠ 0 :=
  HeightPaths.direction (X:=p.Z) (Y:=p.X) (by
    simpa [along,base,tip,inner_sub_left] using p.early_lt)

theorem at_s : rail (A i) f O p.base = p.tip := point_at p.dir _

theorem high : L/4 < up f O p.X := p.beam.center p.pos p.meet.ge

theorem support : Support A B i j f O L p.tip p.X := by
  have w := TiltedLevel.chord p.win p.high zero_le_one le_rfl
    (by simpa using p.meet)
  simpa only [mix,one_smul,sub_self,zero_smul,add_zero] using w

theorem above (d : i ≠ k) (e : chart f O p.tip = chart f O q.tip) :
    up f O q.tip < up f O p.tip := by
  have n := plane_lt f O L p.X (p.win.left k d) q.X
  change plane _ _ _ _ _ q.tip < _ at n
  rw [q.meet] at n
  have b := plane_change (L:=L) (a:=(A i).score p.X) (X:=p.X) e
  rw [p.support.atLevel] at b
  have r := pos_of_mul_pos_left (b ▸ (sub_pos.mpr n) :
    0 < 2*(up f O p.tip-up f O q.tip)*(up f O p.X+L)) (by linarith only [p.pos,p.high])
  linarith only [r]

theorem distinct (d : i ≠ k) : chart f O p.tip ≠ chart f O q.tip :=
  fun e => (p.above q d e).not_ge (q.above p d.symm e.symm).le

end End

end
end Voronoi.SideRails
