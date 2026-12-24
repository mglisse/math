import Voronoi.Bisectors.Coordinates

/-!
# A small correction perpendicular to the chord
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

/-- Rotate the first two components of the chord by a quarter turn.
Its N component is the T component of the chord. -/
def turn (f : Frame R3) (H : R3) := inner ℝ H f.T • f.N - inner ℝ H f.N • f.T

theorem turn_perp (f : Frame R3) (H : R3) : inner ℝ H (turn f H) = 0 := by
  rw [turn,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem turn_component (f : Frame R3) (H : R3) :
    inner ℝ (turn f H) f.N = inner ℝ H f.T := by
  rw [turn,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    f.normN,real_inner_comm f.N f.T,f.NT]
  ring

theorem turn_size (f : Frame R3) (H : R3) : ‖turn f H‖ ≤ 2*‖H‖ := by
  apply (norm_sub_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,f.normN,f.normT,mul_one]
  have e := abs_real_inner_le_norm H f.T
  have g := abs_real_inner_le_norm H f.N
  rw [f.normT] at e
  rw [f.normN] at g
  linarith

def normal (a b : Site R3) (X : R3) :=
  a.residual X + (2:ℝ)⁻¹ • (a.foot X-b.foot X)

theorem normal_perp (p : a.score X = b.score X) :
    inner ℝ (a.foot X-b.foot X) (normal a b X) = 0 := by
  rw [normal,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,a.tie_dot b X p]
  ring

theorem normal_component (g : Data a b O f s d r) (X : R3) :
    inner ℝ (normal a b X) f.N = d/(2*s)*inner ℝ (a.foot X-b.foot X) f.T := by
  have u : inner ℝ (a.u+b.u) (normal a b X) =
      inner ℝ (a.u-b.u) (a.foot X-b.foot X) / 2 := by
    have e : b.residual X = a.residual X + (a.foot X-b.foot X) := by
      unfold Site.residual; abel
    have w := b.residual_orth X
    rw [e,inner_add_right] at w
    rw [normal,inner_add_right,real_inner_smul_right,inner_add_left,
      inner_add_left,inner_sub_left,Site.residual_orth]
    linarith
  rw [g.plus,g.minus,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (normal a b X) f.N,real_inner_comm (a.foot X-b.foot X) f.T] at u
  have ps := g.positive
  field_simp
  linarith

end
end Voronoi.Bisectors
