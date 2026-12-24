import Voronoi.Bisectors.Form

/-!
# Reading off the coordinates of a point on the bisector
-/

namespace Voronoi.Bisectors

open Finset Filter Exponent Envelope
open scoped Classical Topology
noncomputable section

variable {a b k : Site R3} {X Y V W U H O : R3} {f : Frame R3}
variable {s d t r z m n u v w y : ℝ} {C : Sheet}

def point (f : Frame R3) (O : R3) (t z w : ℝ) :=
  O + (t • f.N + z • f.T + w • f.e)

theorem read (f : Frame R3) (O X : R3) :
    point f O (uCoord f O X) (vCoord f O X) (wCoord f O X) = X := by
  rw [point,uCoord,vCoord,wCoord,← f.split,add_sub_cancel]

@[simp] theorem coordinate_u (f : Frame R3) (O : R3) (t z w : ℝ) :
    uCoord f O (point f O t z w) = t := by
  simp [uCoord,point,inner_add_left,real_inner_smul_left,
    f.normN]

@[simp] theorem coordinate_v (f : Frame R3) (O : R3) (t z w : ℝ) :
    vCoord f O (point f O t z w) = z := by
  simp [vCoord,point,inner_add_left,real_inner_smul_left,f.NT,
    f.normT]

@[simp] theorem coordinate_w (f : Frame R3) (O : R3) (t z w : ℝ) :
    wCoord f O (point f O t z w) = w := by
  simp [wCoord,point,inner_add_left,real_inner_smul_left,f.Ne,f.Te,
    f.norme]

theorem unchanged (p : inner ℝ V f.N = 0) : uCoord f O (X+V) = uCoord f O X := by
  rw [uCoord,uCoord,inner_sub_left,inner_add_left,p,add_zero,inner_sub_left]

end
end Voronoi.Bisectors
