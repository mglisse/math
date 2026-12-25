import Voronoi.OppositeRays.Approx

/-!
# Orthogonality and the sign of a long projection
-/

namespace Voronoi.OppositeRays

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Transverse Nearby Breadth TransverseCap
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O P Q U V X Y Z : R3} {a b c d t r s ε η δ θ J H A B C D E K M R : ℝ}
variable {n m q : ℕ} {F : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {W F' G : R3}

theorem Approx.perp (p : Approx U P t ε) (e : inner ℝ P N = 0) :
    |inner ℝ U N| ≤ ε*‖N‖ := by
  have v := p.dot N
  rw [e,zero_sub,abs_neg,abs_mul,abs_of_pos p.pos] at v
  exact le_of_mul_le_mul_left (by linarith only [v]) p.pos

/-- A normal difference perpendicular to one displacement is
nearly perpendicular to the opposite displacement. -/
theorem error (p : Approx U P t ε) (w : Approx (-U) W s (2*ε))
    (e : inner ℝ P N = 0) :
    inner ℝ W N ≤ 3*ε*s*‖N‖ := by
  have a := (abs_le.mp (w.dot N)).2
  rw [inner_neg_left] at a
  linarith only [a,mul_le_mul_of_nonneg_left (abs_le.mp (p.perp e)).1 w.pos.le]

theorem projection (u : ‖U‖ = 1) (p : Approx U P t ε) (q : Approx U Q s (2*ε))
    (tiny : ε ≤ 1/10) :
    t*s ≤ 2*inner ℝ P Q := by
  have small : 2*ε ≤ 1 := by linarith only [tiny]
  have e := (abs_le.mp (p.dot Q)).1
  rw [real_inner_comm Q U] at e
  have a : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans p.near) p.pos
  linarith only [e,mul_le_mul_of_nonneg_left (q.aligned u) p.pos.le,
    mul_le_mul_of_nonneg_left (q.size u small) (mul_nonneg a p.pos.le),
    mul_le_mul_of_nonneg_right tiny (mul_pos p.pos q.pos).le,mul_pos p.pos q.pos]

theorem corner (u : ‖U‖ = 1) (p : Approx U P t ε) (q : Approx (-U) Q s ε)
    (tiny : ε ≤ 1/10) :
    Approx (-U) (Q-P) (t+s) ε ∧ t+s ≤ 2*‖Q-P‖ := by
  have a := q.add p.rev
  rw [← sub_eq_add_neg,add_comm s] at a
  have n : ‖-U‖ = 1 := by rw [norm_neg,u]
  have d := real_inner_le_norm (Q-P) (-U)
  rw [n,mul_one] at d
  exact ⟨a,by linarith only [a.aligned n,d,mul_le_mul_of_nonneg_right tiny a.pos.le,a.pos]⟩

end
end Voronoi.OppositeRays
