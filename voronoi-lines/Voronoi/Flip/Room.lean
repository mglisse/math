import Voronoi.Flip.Winner

/-!
# A uniform scale for the length and two angular tests
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

/-- A is both a common spatial window and the coefficient in the
angular budget H = A s. Only A is fixed before sending s to zero. -/
structure Room (ε A B x w d : ℝ) : Prop where
  pos : 0 < A
  here : |x| < A
  tilt : d < ε*A
  gain : B < A*w

theorem eventually_room (pe : 0 < ε) (x d B : ℝ) (pw : 0 < w) :
    ∀ᶠ A in atTop, Room ε A B x w d := by
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop |x|,eventually_gt_atTop (d/ε),
    eventually_gt_atTop (B/w)] with A p r h g
  exact ⟨p,r,(div_lt_iff₀' pe).mp h,(div_lt_iff₀ pw).mp g⟩

theorem Room.caps (h : Room ε A B x w D) (b : 1 ≤ B)
    (M : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), M*(A*s) < 1/(2*B) ∧ 2*(s*w) < A := by
  have b₀ : 0 < B := by linarith
  have a₀ := h.pos
  have t := (show ContinuousAt (fun s => M*(A*s)) (0:ℝ) by fun_prop).eventually_lt_const
    (show M*(A*0) < 1/(2*B) by rw [mul_zero,mul_zero]; positivity)
  have v := (show ContinuousAt (fun s => 2*(s*w)) (0:ℝ) by fun_prop).eventually_lt_const
    (show 2*(0*w) < A by simpa using a₀)
  exact (t.and v).filter_mono nhdsWithin_le_nhds

theorem Room.angles (h : Room ε A B x w D) (pe : 0 < ε)
    (pw : 0 < w) (ps : 0 < s) (b : 1 ≤ B) (lo : 1 ≤ B*θ)
    (hi : B*θ ≤ 2) (cap : 2*(s*w) < A) :
    θ ∈ Set.Ioo (1/(2*B)) (3/B) ∧
    s*w*(s*D) < ε*(s*w*B)*(A*s) ∧
    A*(A*s) < A^3*(s*w*B)*θ^2 ∧
    s*w*B*θ < A ∧ s*w ≤ s*w*B*θ := by
  have a₀ := h.pos
  have b₀ : 0 < B := by linarith
  refine ⟨⟨(div_lt_iff₀ (by positivity : 0 < 2*B)).mpr ?_,
    (lt_div_iff₀ b₀).mpr ?_⟩,?_,?_,?_,?_⟩
  · linarith only [lo]
  · linarith only [hi]
  · have g := h.tilt.trans_le (le_mul_of_one_le_right (mul_pos pe a₀).le b)
    linarith only [mul_lt_mul_of_pos_left g (by positivity : 0 < s*w*s)]
  · have g : 1 ≤ (B*θ)^2 := one_le_pow₀ lo
    have e := h.gain.trans_le (le_mul_of_one_le_right (mul_pos a₀ pw).le g)
    apply lt_of_mul_lt_mul_left _ b₀.le
    linarith only [mul_lt_mul_of_pos_left e (by positivity : 0 < A*A*s)]
  · linarith only [cap,mul_le_mul_of_nonneg_left hi (mul_pos ps pw).le]
  · linarith only [mul_le_mul_of_nonneg_left lo (mul_pos ps pw).le]

end
end Voronoi.Flip
