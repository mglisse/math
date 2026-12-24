import Voronoi.Arena.Window

/-!
# Testing three offsets at one observation
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

theorem closest (u : Site R3) (O X : R3) : dist (u.foot O) O ≤ dist (u.foot X) O := by
  rw [dist_comm,dist_comm (u.foot X),dist_eq_norm,dist_eq_norm]
  exact le_of_sq_le_sq (u.closest O (u.station X)) (norm_nonneg _)

theorem Aim.ray (y : Aim f A B N α) (pr : 0 < r)
    (b : ‖X-O-r • f.V α 0‖ ≤ r*α/10) :
    Ray f A B O X ∧ accuracy*(r*α) < limit f O X := by
  obtain ⟨h,t,w⟩ := components b
  have v := mul_le_mul_of_nonneg_left y.small pr.le
  have u := mul_pos pr y.pos
  have p : 0 < depth f O X := by linarith only [(abs_le.mp h).1,v,pr]
  have z : r*α/2 < side f O X := by linarith only [(abs_le.mp t).1,u]
  refine ⟨⟨p,?_,?_,by linarith only [w,z,u]⟩,?_⟩
  · have g : depth f O X ≤ 2*r := by linarith only [(abs_le.mp h).2,v,pr]
    linarith only [mul_le_mul_of_nonneg_right y.start p.le,mul_le_mul_of_nonneg_left g
      y.pos.le,z,u]
  · have g : r ≤ 2*depth f O X := by linarith only [(abs_le.mp h).1,v,pr]
    linarith only [mul_le_mul_of_nonneg_right y.stop p.le,mul_le_mul_of_nonneg_left g
      y.pos.le,(abs_le.mp t).2,u]
  unfold limit accuracy
  linarith only [mul_lt_mul_of_pos_left z tuned.pos,mul_pos tuned.pos u]

theorem Aim.view (y : Aim f A B N α) (pr : 0 < r) (e : X-Q = r • N)
    (h : dist Q O ≤ accuracy*(r*α)) (x : dist (u.foot O) O ≤ accuracy*(r*α))
    (z : dist (v.foot O) O ≤ accuracy*(r*α)) (p : dist (w.foot O) O ≤ accuracy*(r*α)) :
    View f A B O X u v w := by
  obtain ⟨a,t⟩ := y.ray pr (Arena.error y pr e h)
  exact ⟨a,by rw [Fits,←dist_eq_norm]; exact x.trans_lt t,
    by rw [Fits,←dist_eq_norm]; exact z.trans_lt t,
    by rw [Fits,←dist_eq_norm]; exact p.trans_lt t⟩

end
end Voronoi.Arena
