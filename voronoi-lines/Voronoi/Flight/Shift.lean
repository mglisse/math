import Voronoi.Flight.Algebra

/-!
# Predicting direction and distance at a larger empty ball
-/

namespace Voronoi.Flight

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {signs : Bool → Bool} {V₀ W₀ : R3} {B₀ : ℕ}
open Travel
variable {H₀ h ℓ α β γ : ℝ}

def drift (S : Sample R3 χ) (j : Finset S.label) (x y : S.label) : ℝ :=
  S.r j*inner ℝ (S.L y).u (normal S j x)

def width (S : Sample R3 χ) (i : Finset S.label) (x y : S.label) :=
  ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖

/-- At the contact on x, measure the turn against a chord to y and
the change of direction from x to y. D measures a displacement along y. A multiplies D
by the ratio of the radii. -/
structure Jump (S : Sample R3 χ) (i j : Finset S.label) (x y : S.label) (D A : ℝ) : Prop where
  start : i ∈ S.M
  finish : j ∈ S.M
  left : x ∈ i
  right : x ∈ j
  hit : y ∈ i
  pos : 0 < D
  scale : A*S.r i = S.r j*D
  large : 64*‖S.Q i y-S.Q i x‖ ≤ A
  along : D ≤ 3*|inner ℝ (S.L y).u (S.Q i y-S.Q i x)|
  tilt : 16*S.r i*‖normal S i x-normal S j x‖ * ‖(S.L y).u-(S.L x).u‖ ≤ D
  turn : 1024*S.r j*‖normal S i x-normal S j x‖ * width S i x y ≤ A^2

namespace Jump
variable (g : Jump S i j x y D A)
include g

theorem chord_pos : 0 < ‖S.Q i y-S.Q i x‖ := by
  have v := abs_real_inner_le_norm (S.L y).u (S.Q i y-S.Q i x)
  rw [(S.L y).unit,one_mul] at v
  linarith only [g.along,g.pos,v]

theorem initial :
    0 < A := by linarith only [g.large,g.chord_pos]

theorem support :
    -(A^2)/512 ≤ 2*S.r j*inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
  let V := Height.h (S.L x).u (S.Q i y-S.Q i x)
  have f := real_inner_le_norm (normal S i x-normal S j x) V
  change _ ≤ _ * width S i x y at f
  dsimp only [V] at f
  conv_lhs at f =>
    rw [Height.horizontal,inner_sub_right,real_inner_smul_right,
      real_inner_comm (S.L x).u,inner_sub_right (S.L x).u,normal_orth,normal_orth,
      sub_self,mul_zero,sub_zero,inner_sub_left]
  have w := chord g.start g.left g.hit
  have b : 0 ≤ inner ℝ (normal S i x) (S.Q i y-S.Q i x) :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans_eq w.symm)
      (mul_pos (by norm_num) (S.positive_r _ g.start))
  linarith only [g.turn,mul_le_mul_of_nonneg_left f (S.positive_r _ g.finish).le,
    mul_nonneg (S.positive_r _ g.finish).le b]

theorem test :
    2*step S i j x*drift S j x y + (drift S j x y)^2/2 ≤
      A^2/512 + 4*‖S.Q i y-S.Q i x‖^2 + 4*‖(S.L y).u-(S.L x).u‖^2*(step S i j x)^2 := by
  let b := drift S j x y
  let s := step S i j x
  let W := (S.Q i y-S.Q i x)+s • ((S.L y).u-(S.L x).u)
  have e : S.Q i y-S.Q j x+(s+b/2) • (S.L y).u = W + (b/2) • (S.L y).u := by
    dsimp only [W]
    rw [add_smul,smul_sub,show s • (S.L x).u = S.Q j x-S.Q i x from (Travel.travel ..).symm]
    abel
  have a : ‖W‖ ≤ ‖S.Q i y-S.Q i x‖+|s| * ‖(S.L y).u-(S.L x).u‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_eq_abs]
  have l := Aspect.test_shift g.finish g.right y i (s+b/2)
  conv_rhs at l => rw [e]
  have z := l.trans (norm_shift (S.L y).unit a b)
  rw [inner_add_right,real_inner_smul_right,real_inner_comm (S.L y).u] at z
  have m : inner ℝ (normal S j x) (S.Q i y-S.Q j x) =
      inner ℝ (normal S j x) (S.Q i y-S.Q i x) := by
    rw [← sub_sub_sub_cancel_right (S.Q i y) (S.Q j x) (S.Q i x),inner_sub_right,
      real_inner_comm (S.Q j x-S.Q i x),orth_foot,sub_zero]
  rw [m] at z
  dsimp only [b,s,drift] at z ⊢
  linarith only [z,g.support]

end Jump

end
end Voronoi.Flight
