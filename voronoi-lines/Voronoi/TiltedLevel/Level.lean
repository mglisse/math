import Voronoi.TiltedLevel.Project

/-!
# Small and large contacts on two opposite rays
-/

namespace Voronoi.TiltedLevel

open Finset Exponent Exponent.Mixed CenterSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {A : α → Site E} {B : β → Site E}
variable {i k : α} {j l : β} {f : Frame E}
variable {X Y P Q U N O : E} {t u s h a b c H L : ℝ} {D : Site E}

structure Beam (f : Frame E) (O X P : E) : Prop where
  side : 0 < along f O P
  narrow : ‖P-O‖ < 2*along f O P
  low : 256*|up f O P| < along f O P
  high : along f O P < up f O X

theorem Beam.small (p : Beam f O X P) (pos : 0 < L) (s : along f O P ≤ L/4) :
    lift f O L P < L^2 := by
  have n : ‖P-O‖ ≤ L/2 := by linarith only [s,p.narrow]
  have z : up f O P ≤ L/4 := by linarith only [s,p.low,pos,le_abs_self (up f O P)]
  unfold lift
  nlinarith only [sq_le_sq' (show -(L/2) ≤ ‖P-O‖ by linarith [norm_nonneg (P-O)]) n,
    mul_le_mul_of_nonneg_left z pos.le,sq_pos_of_pos pos]

theorem large (pos : 0 < L) (s : 4*L ≤ along f O P) :
    L^2 < lift f O L P := by
  have n := (le_abs_self _).trans (along_bound f O P)
  have z := (neg_le_abs _).trans (up_bound f O P)
  unfold lift
  nlinarith only [mul_le_mul_of_nonneg_left z pos.le,sq_pos_of_pos pos,
    mul_nonneg (sub_nonneg.mpr (s.trans n)) (show 0 ≤ ‖P-O‖+2*L by positivity)]

theorem Beam.center (p : Beam f O X P) (pos : 0 < L) (h : L^2 ≤ lift f O L P) :
    L/4 < up f O X :=
  (lt_of_not_ge (fun s => h.not_gt (p.small pos s))).trans p.high

theorem Beam.band (p : Beam f O X P) (pos : 0 < L) (h : lift f O L P = L^2) :
    L/4 < along f O P ∧ along f O P < 2*L ∧ |up f O P| ≤ L/100 :=
  have m := (abs_lt.mp (size pos h.le)).2
  ⟨lt_of_not_ge (fun s => h.ge.not_gt (p.small pos s)),m,by linarith only [m,p.low,pos]⟩

theorem level (p : Win A B i j X) (pos : 0 < L)
    (u : Beam f O X ((A i).foot X)) (v : Beam (turn f) O X ((B j).foot X))
    (a : 0 ≤ t) (b : t ≤ 1) (h : t*lift f O L ((A i).foot X)+(1-t)*lift f O L ((B j).foot X) = L^2) :
    Support A B i j f O L (mix ((A i).foot X) ((B j).foot X) t) X := by
  apply chord p _ a b h
  by_cases r : L^2 ≤ lift f O L ((A i).foot X)
  · exact u.center pos r
  apply v.center pos
  change L^2 ≤ lift f O L ((B j).foot X)
  by_contra! w
  rcases a.eq_or_lt with e|e
  · rw [←e] at h
    linarith only [h,w]
  linarith only [h,mul_pos e (sub_pos.mpr (lt_of_not_ge r)),
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr w.le)]

end
end Voronoi.TiltedLevel
