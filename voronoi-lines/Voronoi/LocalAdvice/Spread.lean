import Voronoi.Arena.Stat
import Voronoi.Departure.Regular

/-!
# An actual normal determines the order at a stable slope
-/

namespace Voronoi.LocalAdvice

open Finset Exponent Exponent.Nearest Departure Arena Reach
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c i j : ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

theorem small (a : Aligned f A u) (x : 0 < A) (y : A ≤ t) :
    Angular.Small f u (1/1000) t := by
  have g : tolerance ≤ 1/1000000000000 := tuned.tiny
  constructor
  · linarith only [a.axis,g]
  linarith only [a.tilt,mul_le_mul_of_nonneg_right g x.le,y,x]

theorem sign_at (a : Aligned f A u) (b : Aligned f A v) (x : 0 < A)
    (w : Aim f A B N α) (h : f.Stable (v.u-u.u) α)
    (ord : inner ℝ u.u N ≤ inner ℝ v.u N) : 0 ≤ Axial.view f α (v.u-u.u) := by
  have q : Angular.Window (1/1000) α 0 :=
    ⟨by norm_num,le_rfl,w.pos,by linarith only [w.small],
      by rw [abs_zero]; exact mul_nonneg (by norm_num) w.pos.le⟩
  have y : A ≤ α := by linarith only [w.start,x]
  have z := Angular.spread (small b x y) (small a x y) q h
  have r := (abs_real_inner_le_norm (v.u-u.u) (N-f.V α 0)).trans
    (mul_le_mul_of_nonneg_left w.error (norm_nonneg _))
  rw [inner_sub_right,inner_sub_left (𝕜:=ℝ) _ _ N] at r
  rw [← Axial.view_eq] at z r
  by_contra! h
  rw [abs_of_neg h] at z
  linarith only [h,z,(abs_le.mp r).2,ord]

end
end Voronoi.LocalAdvice
