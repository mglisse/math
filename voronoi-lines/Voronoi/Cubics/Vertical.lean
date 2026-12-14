import Voronoi.Cubics.Box

/-!
# Adjacent vertical lines and their bisector
-/

namespace Voronoi.Cubics

open Exponent Exponent.Nearest Arbitrary Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β : Type} {m n : ℕ} {a b c d t u v w x y z r R ε : ℝ}

variable {p : R3} {j : Fin m} {k : Fin (m+1)}

theorem axis_tie (pe : 0 < ε) :
    (axis (ε^2*t)).score p = (axis (ε^2*(t+1))).score p ↔ p 0 = ε^2*(t+1/2) := by
  have sub (s : ℝ) : (p 0 - s)^2 + (p 1)^2 = ‖p‖^2 - 2*(axis s).score p := by
    rw [← axis_sq, Site.distance]
  have e : ε^2 * (p 0-ε^2*(t+1/2)) =
      (axis (ε^2*(t+1))).score p - (axis (ε^2*t)).score p := by
    linarith only [sub (ε^2*t),sub (ε^2*(t+1))]
  rw [eq_comm,← sub_eq_zero,← e,mul_eq_zero,or_iff_right (by positivity : ε^2 ≠ 0),
    sub_eq_zero]

theorem on_plane (pe : 0 < ε)
    (tie : (axis (ε^2*t)).score p = (axis (ε^2*(t+1))).score p) :
    point ε (t+1/2) (p 2) (ordinate ε p) = p := by
  rw [point,put_height _ pe,← (axis_tie pe).mp tie,pt_eta]

theorem other_axis (pe : 0 < ε) (notLeft : k ≠ j.castSucc) (notRight : k ≠ j.succ) :
    (axis (ε^2*k.val)).score (point ε (j.val+1/2) z u) <
    (axis (ε^2*j.val)).score (point ε (j.val+1/2) z u) := by
  have far : (1/2:ℝ)^2 < ((j.val : ℝ)+1/2-k.val)^2 := by
    have left : k.val ≠ j.val := fun e => notLeft (Fin.ext e)
    have right : k.val ≠ j.val+1 := fun e => notRight (Fin.ext e)
    rcases (show k.val + 1 ≤ j.val ∨ j.val + 2 ≤ k.val from by omega) with a|a
    · have h : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast a
      nlinarith
    · have h : (j.val:ℝ)+2 ≤ k.val := by exact_mod_cast a
      nlinarith
  have closer : ‖(axis (ε^2*j.val)).residual (point ε (j.val+1/2) z u)‖^2 <
      ‖(axis (ε^2*k.val)).residual (point ε (j.val+1/2) z u)‖^2 := by
    rw [axis_sq,axis_sq,point,pt_x,pt_y,add_lt_add_iff_right]
    convert mul_lt_mul_of_pos_left far (by positivity : 0 < ε^4) using 1 <;> ring
  rw [Site.distance,Site.distance] at closer
  linarith

theorem feet_axes (pe : 0 < ε) :
    (axis (ε^2*t)).foot p ≠ (axis (ε^2*(t+1))).foot p := by
  intro e
  rw [axis_foot,axis_foot] at e
  have h : ε^2*t = ε^2*(t+1) := congrArg (fun q : R3 => q 0) e
  nlinarith [sq_pos_of_pos pe]

theorem feet_tilted (t : ℝ) (P : Polynomial ℝ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p : R3, (axis (ε^2*t)).foot p ≠ (tilted P ε).foot p := by
  have cf : Continuous (fun ε : ℝ => 1+ε*(A P+B P*(ε^2*t))) := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt (cf.continuousAt (x:=0))
    (by norm_num : (0:ℝ) < 1+0*(A P+B P*(0^2*t)))] with ε pos p e
  obtain ⟨s,g⟩ := tilt_foot (a:=A P) (b:=B P) (c:=C P) (d:=D P) (ε:=ε) p
  rw [axis_foot,tilted,g] at e
  have u : ε^2*t = s := congrArg (fun q : R3 => q 0) e
  have v : (0:ℝ) = 1+ε*(A P+B P*s) := congrArg (fun q : R3 => q 1) e
  exact ne_of_lt pos (u.symm ▸ v)

end
end Voronoi.Cubics
