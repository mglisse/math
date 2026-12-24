import Voronoi.Steering.Reference
import Voronoi.Stations.Frame

/-!
# A turn on the normal circle has a signed transverse direction
-/

namespace Voronoi.Steering

open Exponent Watch Propagation
open scoped Classical
noncomputable section

variable {u v w : Site R3} {X A : Sphere u} {Y : Sphere v} {P Q N T : R3}
variable {r b B G D d h t R L K σ ξ α ε δ γ η ρ : ℝ} {f : Frame R3}

/-- N points along the lines. T is the center of the normal cap.
The third coordinate increases in the chosen direction of turn. -/
def Cap (f : Frame R3) (X : Sphere u) :=
  ‖u.u-f.N‖ ≤ 1/100000000 ∧ ‖X.n-f.T‖ ≤ 1/100000000

def coord (f : Frame R3) (P : R3) := inner ℝ P f.e

def Faces (f : Frame R3) (P : R3) (ε : ℝ) :=
  |ε| = 1 ∧ ‖P‖ ≤ 2*(ε * coord f P)

theorem along (x : Cap f X) (a : Cap f A) : Stations.Along f (A.n-X.n) := by
  apply Stations.along A.unit X.unit a.2 x.2 x.1
  rw [inner_sub_right,A.orth,X.orth,sub_zero,abs_zero,mul_zero]
  exact norm_nonneg _

theorem measure (x : Cap f X) (a : Cap f A) :
    99 * turn X A ≤ 100 * |coord f A.n - coord f X.n| := by
  unfold coord
  rw [← inner_sub_left]
  exact (along x a).signed

theorem face (x : Cap f X) (a : Cap f A) (z : |ε| = 1)
    (h : 0 ≤ ε*(coord f A.n - coord f X.n)) :
    99 * turn X A ≤ 100 * (ε * coord f (A.n-X.n)) := by
  unfold coord at h ⊢
  rw [inner_sub_left,← abs_of_nonneg h,abs_mul,z,one_mul]
  exact measure x a

theorem step_le (f : Frame R3) (P Q : R3) :
    |coord f P-coord f Q| ≤ ‖P-Q‖ := by
  rw [coord,coord,← inner_sub_left]
  simpa only [f.norme,mul_one] using abs_real_inner_le_norm (P-Q) f.e

theorem multiply (z : |ε| = 1) (b : ℝ) :
    ε * b = |b| ∨ ε * b = -|b| := by
  have x := le_total 0 (ε*b)
  rcases x with x|x
  · have g := abs_of_nonneg x
    rw [abs_mul,z,one_mul] at g
    exact .inl g.symm
  have g := abs_of_nonpos x
  rw [abs_mul,z,one_mul] at g
  exact .inr (by linarith only [g])

end
end Voronoi.Steering
