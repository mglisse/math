import Voronoi.NearAxes.Vector

/-!
# The frame of one reference observation
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

theorem choose (a : Seen S i j x y c) (band : ContactOrder.band S) :
    ∃ f : Frame R3, f.N = normal S i x ∧ f.e = (S.L x).u ∧
      ‖heading S i j x-f.T‖ ≤ 4*c := by
  obtain ⟨f,n,e,d⟩ := Facing.axes a.core.mem a.core.left (heading S i j x)
  refine ⟨f,n,e,?_⟩
  have cmp : 0 ≤ inner ℝ (heading S i j x) (Facing.exchange f).e := by
    change 0 ≤ inner ℝ (heading S i j x) f.T
    rwa [real_inner_comm]
  have z := Polar.aligned (unit a) (Facing.exchange f) cmp
  change ‖heading S i j x-f.T‖ ≤
    2*(|inner ℝ (heading S i j x) f.N| + |inner ℝ (heading S i j x) f.e|) at z
  rw [n,e] at z
  linarith only [z,along a,depth a band]

theorem near (a : Seen S i j x y c) (close : ‖heading S i j x - f.T‖ ≤ 5*c) :
    ‖move S i j x - len S i j x • f.T‖ ≤ 5*c*len S i j x := by
  have e : len S i j x • heading S i j x = move S i j x :=
    (Frame.dir_eq (U:=move S i j x) a.pos).symm
  have h := mul_le_mul_of_nonneg_left close a.pos.le
  rwa [← Real.norm_of_nonneg a.pos.le,← norm_smul,smul_sub,e,mul_comm ‖len S i j x‖,Real.norm_of_nonneg a.pos.le] at h

/-- The direction code is held while both the origin and the frame may
depend on the three-edge test. -/
def face (S : Sample R3 (some d)) (B : R3) (o : Bool) (x : S.label) :=
  if 0 ≤ inner ℝ (S.L x).u B then o else !o

def flip (B : R3) (o : Bool) := if o then B else -B

theorem flip_close (f : Frame R3) (B : R3) (o : Bool) :
    ‖flip B o-(axes f o).e‖ = ‖B-f.e‖ := by
  cases o
  · change ‖-B - -f.e‖ = _
    rw [neg_sub_neg,norm_sub_rev]
  rfl

theorem positive (S : Sample R3 (some d)) (B : R3) (o : Bool) (x : S.label) :
    0 ≤ inner ℝ (chooseDir S.L (face S B o) x).u (flip B o) := by
  unfold chooseDir face
  by_cases a : 0 ≤ inner ℝ (S.L x).u B
  · rw [if_pos a]
    cases o
    · change 0 ≤ inner ℝ (-(S.L x).u) (-B)
      rwa [inner_neg_left,inner_neg_right,neg_neg]
    exact a
  rw [if_neg a]
  have n := le_of_not_ge a
  cases o
  · change 0 ≤ inner ℝ (S.L x).u (-B)
    rwa [inner_neg_right,neg_nonneg]
  change 0 ≤ inner ℝ (-(S.L x).u) B
  rwa [inner_neg_left,neg_nonneg]

end
end Voronoi.NearAxes
