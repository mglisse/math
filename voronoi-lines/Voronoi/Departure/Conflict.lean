import Voronoi.Departure.Motion

/-!
# Comparing the motions of two labels with nearby reference points
-/

namespace Voronoi.Departure

open Exponent Axial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Frame E} {i j k l a b c d : Site E}
variable {u v w p q z X Y Z O P Q U V : E}
variable {x y s t r R D H J K L M A B C α β γ ε η θ τ σ δ ρ : ℝ}

/-- A witness on i against j. Its station on i is close to Z. -/
structure Earlier (f : Frame E) (i j : Site E) (Z : E) (t A : ℝ) : Prop
    extends Pair f i j Z t where
  hit : ∃ X x r, Ray f i X t x r ∧ j.score X ≤ i.score X ∧
    Local i j Z t r (travel i Z X) ∧ |travel i Z X| ≤ A/100000000

theorem Earlier.bound (h : Earlier f i j Z t A) :
    view f t (offset i j Z) ≤ (2*(A/100000000))*view f t (j.u-i.u) := by
  obtain ⟨X,x,r,a,w,g,d⟩ := h.hit
  exact (h.toPair.before g a w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left d (by norm_num)) h.pos.le)

/-- A witness on j moving away from its own anchor. -/
structure Retreat (f : Frame E) (i j : Site E) (Z : E) (t A : ℝ) : Prop
    extends Pair f i j Z t where
  low : A * view f t (j.u-i.u) ≤ 4000000 * view f t (offset i j Z)

theorem later (h : Pair f i j Z t) (onLine : j.foot O = O)
    (near : ‖Z-O‖ ≤ A/100000000) (pos : 0 < A) (site : A ≤ tol*r*t)
    (pg : 1 ≤ γ) (allow : γ * ‖j.u-i.u‖ ≤ 2)
    (ray : Ray f j X t x r) (win : i.score X ≤ j.score X)
    (p : |travel j O X| ≤ γ*(tol*r*t)/4) (motion : Moves j O X (A*γ)) :
    Retreat f i j Z t (A*γ) := by
  have d := travel_le j Z O
  rw [norm_sub_rev] at d
  have e := travel_add j Z O X
  have mul := le_mul_of_one_le_right pos.le pg
  have move : travel j Z X ≤ -(A*γ/2000000) := by
    unfold Moves at motion
    linarith only [e,(abs_le.mp d).2,near,motion,pos,mul]
  have loc : Local i j Z t r (travel j Z X) := by
    refine Local.of_travel ray.pr allow ?_ (by linarith only [pg])
      ((offset_le h.base onLine).trans (by linarith only [near,pos,site]))
    rw [e]
    have w := le_mul_of_one_le_left (pos.le.trans site) pg
    exact (abs_add_le ..).trans (by linarith only [d,near,p,pos,site,w])
  have w := h.after loc ray win (by linarith only [move,pos,mul])
  exact ⟨h,by linarith only [w,mul_le_mul_of_nonneg_right move h.pos.le]⟩

theorem Retreat.positive (h : Retreat f i j Z t A) (pos : 0 < A) : 0 < view f t (offset i j Z) := by
  linarith only [h.low,mul_pos pos h.pos]

theorem conflict {g : ℝ → ℝ} (rate : Growth g) (p : 0 < A) (ps : 0 < g s) (pt : 0 < g t)
    (lo : Earlier f i j Z s (A*g s)) (hi : Earlier f i j Z y (A*g y))
    (l : s ≤ t) (u : t ≤ y) (h : Retreat f i j Z t (A*g t))
    (sign : 0 < view f s (offset i j Z)) : False := by
  have a := lo.bound
  have b := hi.bound
  have z := mul_pos (mul_pos p pt) h.pos
  rcases rate lo.pt l u with same|rapid
  · rw [same.1] at a
    rw [same.2] at b
    linarith only [between l u a b,h.low,z]
  rw [← abs_of_pos sign] at a
  have v := extrapolate l lo.pt lo.stable h.slope a (by positivity) h.pos
    (B:=2*(A*g t/100000000)) (by linarith only [mul_le_mul_of_nonneg_left rapid p.le])
  linarith only [(abs_le.mp v).2,h.low,z]

end
end Voronoi.Departure
