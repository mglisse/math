import Voronoi.Opposite.Jump
import Voronoi.Opposite.Margin

/-!
# The short pair pays for the displacement in a long contact test
-/

namespace Voronoi.Opposite

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ShortPairs
variable {D₀ : S.label → Prop}

namespace Jump
variable (b : Jump S i j x y)
include b

theorem cost (p : Measurements S a t) :
    length S j x y^2 ≤ 4*S.r j*(a i*S.d i)*angle S i j x := by
  have v := congrArg (fun u => length S j x y*u) (rate_mul b.right)
  dsimp only at v
  have w : ‖side S i x y‖ ≤ a i*S.d i :=
    (p.band _ b.left.mem).2 _ b.left.left _ b.left.right
  linarith only [v,mul_le_mul_of_nonneg_left b.turn_cost (S.positive_r _ b.right.mem).le,
    mul_le_mul_of_nonneg_right w (mul_nonneg (S.positive_r _ b.right.mem).le
      (show 0 ≤ angle S i j x from norm_nonneg _))]

/-- At the later observation the old distant contact can be very far
from the fixed foot. Its extra squared distance costs at most a
constant times the squared length of the later short chord. -/
theorem far (p : Measurements S a t) : S.d i^2 ≤ 64*S.r i*(a i*S.d i)*angle S i j x := by
  obtain ⟨z,mz,far⟩ := Travel.distant b.left.mem x
  have h : ‖S.Q i z-S.Q j x‖ ≤ S.d i+length S j x y := by
    linarith only [b.drift,length_pos b.right,Aspect.span b.left.mem b.left.left mz,
      norm_sub_le_norm_sub_add_norm_sub (S.Q i z) (S.Q i x) (S.Q j x)]
  have l := Breadth.chord b.left.mem b.left.left mz
  rw [← Stations.residual_dot] at l
  have r := Breadth.support b.right.mem b.right.left i z
  rw [← Stations.residual_dot] at r
  have w : ‖side S i x z‖ ≤ a i*S.d i := (p.band _ b.left.mem).2 _ b.left.left _ mz
  have e := (real_inner_le_norm (normal S i x-normal S j x) (side S i x z)).trans
    (mul_le_mul_of_nonneg_left w (norm_nonneg _))
  rw [inner_sub_left,← ShortPairs.angle] at e
  unfold side at e
  have u := S.positive_r _ b.left.mem
  have v := S.positive_r _ b.right.mem
  have f : 2*S.r j*inner ℝ (normal S j x) ((S.L x).residual (S.Q i z)) ≤
      2*S.d i^2+2*length S j x y^2 := by
    linarith only [r,pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (S.d i-length S j x y)]
  have q := S.positive_d _ b.left.mem
  apply le_of_mul_le_mul_left _ v
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le far 2) v.le,
    congrArg (fun t => S.r j*t) l,mul_le_mul_of_nonneg_left f u.le,
    mul_le_mul_of_nonneg_left (b.cost p) u.le,mul_le_mul_of_nonneg_left e (mul_pos u v).le,
    mul_le_mul_of_nonneg_right b.radii (sq_nonneg (S.d i)),mul_pos v (sq_pos_of_pos q)]

end Jump

end
end Voronoi.Opposite
