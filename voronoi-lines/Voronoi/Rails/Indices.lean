import Voronoi.Scopes.PayCells

/-!
# Multiplicative comparisons with one common base
-/

namespace Voronoi.Rails

noncomputable section

variable {A B c : ℝ} {m n : ℕ}

def ScaleLe (A : ℝ) (m : ℕ) (u v : ℝ) := u ≤ A^m*v

namespace ScaleLe

theorem trans {u v w : ℝ} (p : 0 ≤ A) (a : ScaleLe A m u v) (b : ScaleLe A n v w) :
    ScaleLe A (m+n) u w := by
  rw [ScaleLe,pow_add,mul_assoc]
  exact le_trans a (mul_le_mul_of_nonneg_left b (pow_nonneg p _))

theorem start {u v : ℝ} (a : u ≤ A*v) : ScaleLe A 1 u v := by
  rwa [ScaleLe,pow_one]

theorem grow {u v : ℝ} (a : ScaleLe A m u v) (p : 0 ≤ A) (g : A ≤ B) (pv : 0 ≤ v) :
    ScaleLe B m u v :=
  le_trans a (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p g _) pv)

theorem step {u v : ℝ} (a : ScaleLe A m u v) (p : 1 ≤ A) (g : m ≤ n) (pv : 0 ≤ v) :
    ScaleLe A n u v :=
  le_trans a (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p g) pv)

theorem top {u v : ℝ} (a : ScaleLe A m u v) (s : c ≤ A) (p : 0 ≤ A) (g : 0 ≤ u) :
    ScaleLe A (1+m) (c*u) v :=
  (start (mul_le_mul_of_nonneg_right s g)).trans p a

end ScaleLe

end
end Voronoi.Rails
