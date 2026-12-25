import Voronoi.OppositeRays.Same

/-!
# The new chord is short compared with the new radius
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

/-- The tube condition for the two outgoing rays follows from
tangency at the shared line. This uses no transverse pair. -/
theorem Sight.short (p : Sight S i j x y U t s ε) (tiny : 10^6*ε ≤ 1) :
    16*t ≤ S.r j ∧ 16*s ≤ S.r j := by
  have pos : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans p.last.near) p.last.pos
  have a : Approx (-U) (S.Q j y-S.Q i x) s (2*ε) :=
    ⟨p.last.pos,p.last.near.trans (by linarith only [mul_nonneg pos p.last.pos.le])⟩
  have e := error p.first a (orth_foot S x j i j)
  rw [norm_normal p.new p.left] at e
  have h := mul_le_mul_of_nonneg_left e (S.positive_r _ p.new).le
  have ss := add_pos p.first.pos p.last.pos
  have low := pow_le_pow_left₀ ss.le (p.span (by linarith only [tiny])).2 2
  have b := mul_le_mul_of_nonneg_right tiny (mul_pos (S.positive_r _ p.new) p.last.pos).le
  have ts : 16*(t+s) ≤ S.r j := by
    apply le_of_mul_le_mul_right _ ss
    linarith only [low,p.inner_new,h,b,mul_pos (S.positive_r _ p.new) p.last.pos,
      mul_pos (S.positive_r _ p.new) p.first.pos]
  constructor <;> linarith only [ts,p.first.pos,p.last.pos]

end
end Voronoi.OppositeRays
