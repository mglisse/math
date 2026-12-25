import Voronoi.OppositeRays.Upper

/-!
# Radii cannot fall sharply when just one line is repeated
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

theorem Sight.inner_new (p : Sight S i j x y U t s ε) :
    2*S.r j*inner ℝ (S.Q j y-S.Q i x) (normal S j x) = ‖S.Q j y-S.Q j x‖^2 := by
  rw [← sub_add_sub_cancel (S.Q j y) (S.Q j x) (S.Q i x),inner_add_left,orth_foot,add_zero,
    real_inner_comm (normal S j x)]
  exact chord p.new p.left p.right

theorem Sweep.shared_gap (p : Sweep S i j x y U t s ε)
    (z : Narrow C ε) (g : Modulus A C) (tr : Turn S i A)
    (cap : ‖normal S i x-normal S j x‖ ≤ 1) :
    S.r i ≤ 16*S.r j := by
  by_contra! h
  have v := S.positive_r _ p.new
  have a : Approx (-U) (S.Q j y-S.Q i x) s (2*ε) :=
    ⟨p.last.pos,p.last.near.trans (by linarith only [mul_pos z.pos p.last.pos])⟩
  have b := p.control z g tr cap (by linarith only [h,v]) a
  rw [inner_sub_right] at b
  have k := support p.old p.shared j y
  rw [real_inner_comm (S.Q j y-S.Q i x)] at k
  have m := p.last.size p.axis (by linarith only [z.cap])
  have e := pow_le_pow_left₀ (norm_nonneg _) m 2
  have w : 32*S.r j*inner ℝ (S.Q j y-S.Q i x) (normal S i x) ≤ 4*s^2 := by
    rcases le_total 0 (inner ℝ (S.Q j y-S.Q i x) (normal S i x)) with l|l
    · linarith only [mul_le_mul_of_nonneg_right h.le l,k,e]
    linarith only [mul_nonpos_of_nonneg_of_nonpos v.le l,sq_nonneg s]
  have low := pow_le_pow_left₀ (add_pos p.first.pos p.last.pos).le (p.span z.cap).2 2
  linarith only [low,w,b,p.inner_new,sq_nonneg t,mul_pos p.first.pos p.last.pos]

end
end Voronoi.OppositeRays
