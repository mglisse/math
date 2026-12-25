import Voronoi.OppositeRays.Shared

/-!
# Both repeated lines force a large increase in radius
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

/-- Compare the two projections of the same center onto the tested
lines, using the displacement on the second line as test vector. -/
theorem reading (m : k ∈ S.M) (x y : S.label) (i j : Finset S.label) :
    S.r k*inner ℝ (S.Q j y-S.Q i y) (normal S k x) =
      inner ℝ (S.Q k y-S.Q k x) (S.Q j y-S.Q i y) := by
  rw [← real_inner_smul_right,residual m,← sub_add_sub_cancel (S.X k) (S.Q k y) (S.Q k x),
    inner_add_right,← residual m,real_inner_smul_right,orth_foot,mul_zero,zero_add,real_inner_comm]

theorem Sweep.increase (p : Sweep S i j x y U t s ε)
    (z : Narrow C ε) (g : Modulus A C) (tr : Turn S i A)
    (cap : ‖normal S i x-normal S j x‖ ≤ 1) (m : y ∈ i) :
    256*S.r i ≤ S.r j := by
  by_contra! h
  have b := p.control z g tr cap h.le (p.along m)
  rw [inner_sub_right,mul_sub,mul_assoc (100:ℝ),reading p.new] at b
  let W := S.Q j y-S.Q i y
  have l := projection p.axis (p.span z.cap).1 (p.along m) z.cap
  have d := p.old_near m
  have e : ‖W‖ ≤ 2*s := (p.along m).size p.axis (by linarith only [z.cap])
  have k : S.r i*inner ℝ W (normal S i x) ≤ ε*s*(2*s) := by
    unfold W
    rw [reading p.old]
    exact (real_inner_le_norm _ _).trans (mul_le_mul d e (norm_nonneg _)
      (mul_pos z.pos p.last.pos).le)
  have w : S.r j*inner ℝ W (normal S i x) ≤ 512*ε*s^2 := by
    rcases le_total 0 (inner ℝ W (normal S i x)) with r|r
    · linarith only [mul_le_mul_of_nonneg_right h.le r,k]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (S.positive_r _ p.new).le r,
      mul_nonneg z.pos.le (sq_nonneg s)]
  unfold W at w
  linarith only [b,w,l,mul_le_mul_of_nonneg_right z.tiny (sq_nonneg s),
    sq_nonneg s,mul_pos p.first.pos p.last.pos]

end
end Voronoi.OppositeRays
