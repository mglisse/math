import Voronoi.Exponent.Geometry
import Voronoi.Exponent.Crossing

/-!
# Extending a normal and moving the station

The obstruction underlying (15) in EXPONENT.md. Strict losses at the
first center and weak wins at the second suffice. The comparisons in
the station direction need to be checked only at ties.
-/

namespace Voronoi.Exponent.Site

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At fixed normal displacement W, vary the station. -/
noncomputable def parallel (c : Site E) (W : E) (s : ℝ) : E := c.atStation s + W

@[simp] theorem parallel_at (c : Site E) (X : E) :
    c.parallel (c.residual X) (c.station X) = X := by
  change c.foot X + (X - c.foot X) = X
  abel

theorem parallel_deriv (c : Site E) (W : E) (s : ℝ) :
    HasDerivAt (c.parallel W) c.u s := by
  simpa only [one_smul] using
    (((hasDerivAt_id' s).smul_const c.u).const_add c.p).add_const W

/-- Extending the normal ray preserves a strict loss, even if the
competing lines intersect. Test the fixed winning foot from X. -/
theorem ray_loss (c i : Site E) {X : E} (loss : c.score X < i.score X)
    {k : ℝ} (hk : 1 ≤ k) :
    c.score (c.foot X + k • c.residual X) < i.score (c.foot X + k • c.residual X) := by
  let Y := c.foot X + k • c.residual X
  let P := c.foot X
  let Q := i.foot X
  have height : c.station Y = c.station X := by
    unfold Y
    change inner ℝ c.u (c.atStation (c.station X) + k • c.residual X) = _
    rw [inner_add_right,real_inner_smul_right,residual_orth,mul_zero,add_zero]
    exact c.station_at _
  have proj : c.foot Y = P := by unfold foot; rw [height]; rfl
  have test : inner ℝ Y Q - ‖Q‖^2/2 ≤ i.score Y := by
    unfold Q foot
    rw [power_at]
    exact sub_le_self _ (by positivity)
  have pd : inner ℝ Y P - ‖P‖^2/2 = c.score Y := by
    rw [← proj, power]
  have atX : inner ℝ X Q - ‖Q‖^2/2 - (inner ℝ X P - ‖P‖^2/2) > 0 := by
    unfold P Q
    rw [power,power]
    exact sub_pos.mpr loss
  have slope : 0 < inner ℝ (c.residual X) (Q-P) := by
    change 0 < inner ℝ (X-P) (Q-P)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq]
    have h := sq_nonneg ‖P-Q‖
    rw [norm_sub_sq_real] at h
    linarith
  have monotone : inner ℝ X Q - ‖Q‖^2/2 - (inner ℝ X P - ‖P‖^2/2) ≤
      inner ℝ Y Q - ‖Q‖^2/2 - (inner ℝ Y P - ‖P‖^2/2) := by
    have eq : Y = X+(k-1) • c.residual X := by
      unfold Y residual
      module
    rw [eq,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have h := mul_nonneg (sub_nonneg.mpr hk) slope.le
    rw [inner_sub_right] at h
    linarith
  change c.score Y < i.score Y
  linarith

/-- Increasing the station, all crossings of this comparison point upwards. -/
theorem parallel_up (i j c : Site E) (W : E) {s t : ℝ}
    (ordered : ∀ r ∈ Icc s t, i.score (c.parallel W r) = j.score (c.parallel W r) →
      0 < inner ℝ (i.foot (c.parallel W r) - j.foot (c.parallel W r)) c.u) :
    Crossing.Up (fun r => i.score (c.parallel W r) - j.score (c.parallel W r)) s t := by
  refine ⟨?_,fun r hr h => ⟨_,ordered r hr (sub_eq_zero.mp h),
    i.gap_deriv j (c.parallel_deriv W r)⟩⟩
  exact (continuous_iff_continuousAt.mpr fun r =>
    (i.gap_deriv j (c.parallel_deriv W r)).continuousAt).continuousOn

/-- The middle line is squeezed between two strictly better lines at X.
At Y it wins against both. Parallel residuals pointing the same way
force the residual at Y to be shorter, provided the indicated order
holds at ties throughout the station segment at the second radius. -/
theorem middle_shorter (a c b : Site E) {X Y : E} {k : ℝ}
    (left : c.score X < a.score X) (right : c.score X < b.score X)
    (winA : a.score Y ≤ c.score Y) (winB : b.score Y ≤ c.score Y)
    (same : c.residual Y = k • c.residual X)
    (ca : ∀ s ∈ Icc (c.station Y) (c.station X),
      let Z := c.parallel (c.residual Y) s
      c.score Z = a.score Z → 0 < inner ℝ (c.foot Z - a.foot Z) c.u)
    (bc : ∀ s ∈ Icc (c.station X) (c.station Y),
      let Z := c.parallel (c.residual Y) s
      b.score Z = c.score Z → 0 < inner ℝ (b.foot Z - c.foot Z) c.u) : k < 1 := by
  by_contra! h
  have start : c.parallel (c.residual Y) (c.station X) =
      c.foot X + k • c.residual X := by rw [same]; rfl
  rcases lt_or_ge (c.station Y) (c.station X) with htime|htime
  · have positive := (c.parallel_up a c (c.residual Y) ca).positive_of_nonneg htime
      (by rw [parallel_at]; exact sub_nonneg.mpr winA)
    rw [start] at positive
    exact (c.ray_loss a left h).not_ge (sub_pos.mp positive).le
  · have positive := (b.parallel_up c c (c.residual Y) bc).positive htime
      (by rw [start]; exact sub_pos.mpr (c.ray_loss b right h))
    rw [parallel_at] at positive
    exact winB.not_gt (sub_pos.mp positive)

end Voronoi.Exponent.Site
