import Voronoi.StarTriples.Project
import Voronoi.ContactOrder.Motion

/-!
# Small feet give a direction nearly perpendicular to the contact normal and the line
-/

namespace Voronoi.NearAxes

open Finset Exponent Exponent.Count Exponent.Nearest Angular Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n q m b : ℕ} {S : Sample R3 (some d)}
variable {i j k : Finset S.label} {x y u v : S.label}
variable {c t r A C : ℝ} {X V B O : R3} {f : Frame R3} {o : Bool}
variable {p : Polar.Parameters R3 q} {w : S.label → Bool}

structure Fine (p : Polar.Parameters R3 q) (c : ℝ) : Prop where
  pos : 0 < c
  mesh : 1000*c ≤ p.δ

theorem Fine.tiny (g : Fine p c) : 1000*c ≤ 1 := g.mesh.trans
  (p.small.trans (by norm_num))

/-- The travel length is measured on the first line. -/
def len (S : Sample R3 (some d)) (i j : Finset S.label) (x : S.label) :=
  ‖move S i j x‖

def heading (S : Sample R3 (some d)) (i j : Finset S.label) (x : S.label) :=
  Frame.direction (move S i j x)

structure Seen (S : Sample R3 (some d)) (i j : Finset S.label) (x y : S.label)
    (c : ℝ) : Prop where
  core : S.Hit i x y
  hit : S.Hit j x y
  pos : 0 < len S i j x
  cap : len S i j x ≤ c
  small : ∀ l, l = x ∨ l = y → ‖S.Q j l - S.Q i l‖ ≤ c*len S i j x

theorem unit (a : Seen S i j x y c) : ‖heading S i j x‖ = 1 := Frame.dir_unit a.pos

theorem along (a : Seen S i j x y c) :
    |inner ℝ (heading S i j x) (S.L x).u| ≤ c := by
  apply (mul_le_mul_iff_right₀ a.pos).mp
  rw [← abs_of_pos a.pos,← abs_mul,← real_inner_smul_left]
  have h : len S i j x • heading S i j x = move S i j x :=
    (Frame.dir_eq (U:=move S i j x) a.pos).symm
  rw [abs_of_pos a.pos,h,resolve a.core.mem a.hit.mem,inner_add_left,real_inner_smul_left,
    real_inner_comm (S.L x).u (normal S j x-normal S i x),inner_sub_right,
    normal_orth,normal_orth,sub_zero,mul_zero,add_zero]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(S.L x).unit,mul_one,mul_comm (len _ _ _ _)]
  exact a.small _ (.inl rfl)

theorem depth (a : Seen S i j x y c) (band : ContactOrder.band S) :
    |inner ℝ (heading S i j x) (normal S i x)| ≤ c := by
  let D := ‖normal S j x-normal S i x‖
  have p := (band _ a.hit.mem).1
  have l : S.r j*D ≤ len S i j x := (offsets a.core.mem a.hit.mem x).2
  have sm : D ≤ c := (le_mul_of_one_le_left (norm_nonneg _) p).trans (l.trans a.cap)
  apply (mul_le_mul_iff_right₀ a.pos).mp
  rw [← abs_of_pos a.pos,← abs_mul,← real_inner_smul_left]
  have h : len S i j x • heading S i j x = move S i j x :=
    (Frame.dir_eq (U:=move S i j x) a.pos).symm
  rw [abs_of_pos a.pos,h,normal_dot a.core.mem a.hit.mem a.core.left a.hit.left,
    abs_div,abs_neg,abs_of_nonneg (by have := S.positive_r _ a.hit.mem; positivity),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have w := mul_le_mul l sm (show 0 ≤ D from norm_nonneg _) a.pos.le
  unfold D at w
  linarith only [w,mul_nonneg a.pos.le (a.pos.le.trans a.cap)]

end
end Voronoi.NearAxes
