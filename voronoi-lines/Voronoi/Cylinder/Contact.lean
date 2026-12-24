import Voronoi.Departure.Gauge

/-!
# An observation with bounded travel and a small product
-/

namespace Voronoi.Cylinder

open Exponent Departure
open Axial (view)
open scoped Classical
noncomputable section

variable {f g : Frame R3} {a b c d i j k l : Site R3}
variable {O Z X Y P Q u v : R3}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}

def slack := accuracy / 1000000000000
def cap := accuracy / 100

theorem pos : 0 < slack := by unfold slack; have := accurate; positivity
theorem cap_pos : 0 < cap := by unfold cap; have := accurate; positivity
theorem margin : 1000000000*slack ≤ cap := by unfold slack cap; linarith only [accurate]
theorem small : cap ≤ accuracy := by unfold cap; linarith only [accurate]
theorem small' : slack ≤ tol := by linarith only [margin,small,tiny,pos]
theorem one : slack ≤ 1 := small'.trans (by norm_num [tol])
theorem limit : cap ≤ tolerance := by unfold cap accuracy; linarith only [tuned.pos]

/-- At height r and slope t we allow the distance S to exceed r t.
The cost of the distance is its product with the chord length. -/
structure Contact (f : Frame R3) (O : R3) (S : ℝ) (i j : Site R3) (X : R3) (t x r : ℝ)
    : Prop extends Ray f i X t x r where
  pt : 0 < t
  top : t ≤ 1
  thin : |x| ≤ cap*t
  reach : r*t ≤ S
  first : ‖i.foot X-O‖ ≤ S
  last : ‖j.foot X-O‖ ≤ S
  product : S * ‖j.foot X-i.foot X‖ ≤ slack * (r*t)^2
  tie : j.score X = i.score X

theorem foot_foot (i : Site R3) (Y : R3) : i.foot (i.foot Y) = i.foot Y := by
  simp only [Site.foot,Site.station_at]

theorem foot_le (i : Site R3) (Y X : R3) : ‖i.residual Y‖ ≤ ‖i.foot X-Y‖ := by
  rw [norm_sub_rev (i.foot X)]
  exact le_of_sq_le_sq (i.closest Y (i.station X)) (norm_nonneg _)

theorem travel_from (i : Site R3) (Z X : R3) : |travel i Z X| ≤ ‖i.foot X-Z‖ := by
  have v := travel_le i Z (i.foot X)
  rw [travel_norm,foot_foot,← travel_norm] at v
  exact v

theorem offset_from (i j : Site R3) (Z X : R3) :
    ‖j.residual Z‖ ≤ ‖i.residual Z‖ + ‖j.foot X-i.foot X‖ + |travel i Z X| * ‖j.u-i.u‖ := by
  let Y := j.atStation (j.station X-travel i Z X)
  have e : Y-Z = j.foot X-i.foot X + (i.foot Z-Z) - travel i Z X • (j.u-i.u) := by
    unfold Y Site.foot Site.atStation Departure.travel
    module
  have h := foot_le j Z Y
  rw [show j.foot Y = Y by simp only [Y,Site.foot,Site.station_at],e] at h
  refine h.trans ((norm_sub_le ..).trans ?_)
  rw [norm_smul,Real.norm_eq_abs]
  have z := norm_add_le (j.foot X-i.foot X) (i.foot Z-Z)
  rw [norm_sub_rev (i.foot Z) Z] at z
  unfold Site.residual
  linarith only [z]

namespace Contact
variable (h : Contact f O S i j X t x r)
include h

theorem pw : 0 < r*t := mul_pos h.pr h.pt

theorem ps : 0 < S := h.pw.trans_le h.reach

theorem chord : ‖j.foot X-i.foot X‖ ≤ slack*(r*t) := by
  apply le_of_mul_le_mul_left _ h.pw
  linarith only [h.product,mul_le_mul_of_nonneg_right h.reach (norm_nonneg (j.foot X-i.foot X))]

theorem projection (a : Sight f i j t) :
    S*view f t (j.u-i.u) ≤ 2*slack*(r*t)*t := by
  apply le_of_mul_le_mul_left _ h.pr
  linarith only [h.product,mul_le_mul_of_nonneg_left (a.chord h.toRay) h.ps.le]

theorem spread (a : Sight f i j t) :
    S*‖j.u-i.u‖ ≤ 6*slack*(r*t) := by
  apply le_of_mul_le_mul_left _ h.pt
  linarith only [h.projection a,mul_le_mul_of_nonneg_left a.spread h.ps.le]

end Contact

end
end Voronoi.Cylinder
