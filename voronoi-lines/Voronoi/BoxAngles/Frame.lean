import Voronoi.BoxAngles.Turn

/-!
# The tangent direction for one representative pair
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

theorem Move.frame (a : Move S i j x y c) :
    ∃ f : Frame R3, f.N = normal S i x ∧ f.e = (S.L x).u ∧
      ‖heading S i j x-f.T‖ ≤ c := by
  obtain ⟨f,n,e,d⟩ := Facing.axes a.core.mem a.core.left (heading S i j x)
  refine ⟨f,n,e,?_⟩
  have cmp : 0 ≤ inner ℝ (heading S i j x) (Facing.exchange f).e := by
    change 0 ≤ inner ℝ (heading S i j x) f.T
    rwa [real_inner_comm]
  have z := Polar.aligned a.unit (Facing.exchange f) cmp
  change ‖heading S i j x-f.T‖ ≤
    2*(|inner ℝ (heading S i j x) f.N| + |inner ℝ (heading S i j x) f.e|) at z
  rw [n,e,Move.line,abs_zero] at z
  linarith only [z,a.depth]

theorem Move.near (a : Move S i j x y c) (d : ‖heading S i j x-f.T‖ ≤ 2*c) :
    ‖delta S i j x-turn S i j x • f.T‖ ≤ 2*c*turn S i j x := by
  have e : turn S i j x • heading S i j x = delta S i j x := (Frame.dir_eq a.pos).symm
  have h := mul_le_mul_of_nonneg_left d a.pos.le
  rwa [← Real.norm_of_nonneg a.pos.le,← norm_smul,smul_sub,e,mul_comm ‖turn S i j x‖,
    Real.norm_of_nonneg a.pos.le] at h

end
end Voronoi.BoxAngles
