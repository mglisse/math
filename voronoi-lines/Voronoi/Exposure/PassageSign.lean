import Voronoi.Exposure.PassageView

/-!
# The side of a third line is strict at the original record
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

open Metric

theorem interior (hit : S.Hit W i j) {v : ℝ} (t : v ∈ Ioo (0:ℝ) 1) (c : S.label) (r : ℝ) :
    mix v (S.Q W i) (S.Q W j) ≠ (S.L c).atStation r := by
  let R := ‖(S.L i).residual (S.X W)‖
  have g := (S.s.mark _ hit.mem).wins
  have a : S.Q W i ∈ closedBall (S.X W) R := by
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact le_rfl
  have b : S.Q W j ∈ closedBall (S.X W) R := by
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact (g.radius hit.right hit.left).le
  have marks : Recorded d S.L S.M S.X S.color := S.s.checks
  have ne : S.Q W i ≠ S.Q W j := marks.separate _ hit.mem _ hit.left _ hit.right hit.ne
  have h : mix v (S.Q W i) (S.Q W j) ∈ ball (S.X W) R :=
    combo_mem_ball_of_ne a b ne (sub_pos.mpr t.2) t.1 (sub_add_cancel _ _)
  intro e
  rw [e,mem_ball,dist_comm,dist_eq_norm] at h
  exact h.not_ge (g.nearest hit.left c r)

/-- At the vertical through an intermediate line the chord cannot
hit that line. Weak victory of the pair on the sample suffices. -/
theorem nonzero (hit : S.Hit W i j) (up : f.up (S.L c))
    (l : f.dx (S.L c) (S.Q W i) < 0) (r : 0 < f.dx (S.L c) (S.Q W j)) :
    f.det (S.L c) (S.Q W i) (S.Q W j) ≠ 0 := by
  obtain ⟨t,mt,e⟩ := LinearSlice.weight l.le r.le
  have b : t ∈ Ioo (0:ℝ) 1 := by
    rcases mt.1.eq_or_lt with z|p
    · simp [← z,lin,l.ne] at e
    rcases mt.2.eq_or_lt with z|q
    · simp [z,lin,r.ne'] at e
    exact ⟨p,q⟩
  let P := mix t (S.Q W i) (S.Q W j)
  have x : f.dx (S.L c) P = 0 := (f.mix_x _ t _ _).trans e
  intro eq
  have y : f.dy (S.L c) P = 0 :=
    (mul_eq_zero.mp ((View.det_at x).symm.trans eq)).resolve_left (sub_pos.mpr (l.trans r)).ne'
  apply interior hit b c ((f.Z P-inner ℝ (S.L c).p f.U)/inner ℝ (S.L c).u f.U)
  exact f.same (Log.Wall.position up (f.Z P)).symm
    (Complex.ext (sub_eq_zero.mp x) (sub_eq_zero.mp y))

theorem det (up : f.up (S.L c)) :
    ContinuousAt (fun z : (S.label → Site R3) × R3 =>
      f.det (z.1 c) ((z.1 i).foot z.2) ((z.1 j).foot z.2)) (S.L,X) := by
  unfold View.det View.dx View.dy View.xy View.loc
  simp only
  unfold place Site.foot Site.atStation View.Z Site.station
  have u : inner ℝ (S.L c).u f.U ≠ 0 := up
  fun_prop (disch := assumption)

end Flow

end
end Voronoi.Exposure
