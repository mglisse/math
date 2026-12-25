import Voronoi.BoxAngles.Normalize

/-!
# The direction of change of the normal at one end
-/

namespace Voronoi.BoxAngles

open Finset Exponent Exponent.Count Exponent.Nearest Height ContactOrder ShiftAngles
open scoped Classical
noncomputable section

variable {d n m b k : ℕ} {S : Sample R3 (some d)}
variable {i j l w : Finset S.label} {x y u v : S.label}
variable {X N B U O P Q : R3} {f : Frame R3} {p : Polar.Parameters R3 k}
variable {D c A C t r : ℝ} {a : Bool}

def delta (S : Sample R3 (some d)) (i j : Finset S.label) (x : S.label) :=
  normal S j x-normal S i x

def turn (S : Sample R3 (some d)) (i j : Finset S.label) (x : S.label) :=
  ‖delta S i j x‖

def heading (S : Sample R3 (some d)) (i j : Finset S.label) (x : S.label) :=
  Frame.direction (delta S i j x)

/-- The angular reference can differ from the mark used to set
the origin for the comparison of the two lines. -/
structure Move (S : Sample R3 (some d)) (i j : Finset S.label) (x y : S.label)
    (c : ℝ) : Prop where
  core : S.Hit i x y
  hit : S.Hit j x y
  pos : 0 < turn S i j x
  cap : turn S i j x ≤ c

def Resolves (S : Sample R3 (some d)) (i j : Finset S.label) (x y : S.label)
    (O : R3) (c : ℝ) :=
  ∀ u, u = x ∨ u = y → (S.r j)⁻¹ * dist (S.Q j u) O ≤ c*turn S i j x

/-- A small change of normal, but large on the scale of the box
as viewed from the later center. -/
structure Far (S : Sample R3 (some d)) (i j : Finset S.label) (x y : S.label)
    (D c : ℝ) : Prop where
  core : S.Hit i x y
  hit : S.Hit j x y
  pos : 0 < turn S i j x
  cap : turn S i j x ≤ c
  small : 1000*D ≤ c*turn S i j x*S.r j
  posD : 0 < D
  large : 100000*D ≤ S.r i
  start : ∀ u, u = x ∨ u = y → ‖S.Q i u‖ ≤ 201*D
  finish : ∀ u, u = x ∨ u = y → ‖S.Q j u‖ ≤ 201*D

theorem Far.move (h : Far S i j x y D c) : Move S i j x y c :=
  ⟨h.core,h.hit,h.pos,h.cap⟩

namespace Move

variable (u₀ : Move S i j x y c)
include u₀

theorem unit : ‖heading S i j x‖ = 1 := Frame.dir_unit u₀.pos

omit u₀ in
theorem line : inner ℝ (heading S i j x) (S.L x).u = 0 := by
  rw [real_inner_comm,heading,Frame.direction,real_inner_smul_right,
    delta,inner_sub_right,normal_orth,normal_orth,sub_zero,mul_zero]

theorem depth : |inner ℝ (heading S i j x) (normal S i x)| ≤ c/2 := by
  have e : turn S i j x • heading S i j x = delta S i j x := (Frame.dir_eq u₀.pos).symm
  have d : turn S i j x * inner ℝ (heading S i j x) (normal S i x) =
      -(turn S i j x)^2/2 := by
    rw [← real_inner_smul_left,e,turn,delta,inner_sub_left,norm_sub_sq_real,
      real_inner_self_eq_norm_sq,norm_normal u₀.core.mem u₀.core.left,norm_normal u₀.hit.mem u₀.hit.left]
    ring
  have v := mul_left_cancel₀ u₀.pos.ne' (show
      turn S i j x * inner ℝ (heading S i j x) (normal S i x) =
        turn S i j x * (-(turn S i j x)/2) by rw [d]; ring)
  rw [v,abs_div,abs_neg,abs_of_pos u₀.pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right u₀.cap (by norm_num)

end Move

end
end Voronoi.BoxAngles
