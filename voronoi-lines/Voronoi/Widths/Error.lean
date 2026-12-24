import Voronoi.Nesting.Linear

/-!
# Controlling the travel cost when the short line changes
-/

namespace Voronoi.Widths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder ShortPairs Soft
variable {o : Bool} {a₁ b₁ h : ℝ}

theorem one_sided (p : 0 < L) (q : 1/2 ≤ ρ) (r : ρ ≤ 2)
    (b : |b₁| ≤ L) (l : L ≤ 2*|b₁|) (tiny : 1000000*L ≤ s)
    (u : 0 ≤ H) (v : H ≤ L) (w : 0 ≤ D) (nσ : 0 ≤ σ)
    (h : 1000000*D*H ≤ s*L) (g : 1000000*D*σ ≤ s)
    (t : Travel.orient o b₁ ≤ 0)
    (test : 2*a₁*b₁+(ρ-1)*b₁^2 ≤ H^2/ρ+2*|b₁| *H+2*D*(H+ρ*|b₁| *σ)) :
    -s ≤ 1000*Travel.orient o a₁ := by
  have pos : 0 < ρ := by linarith only [q]
  have h₁ : H^2/ρ ≤ 2*L^2 := by
    rw [div_le_iff₀ pos]
    linarith only [pow_le_pow_left₀ u v 2,mul_le_mul_of_nonneg_left q (sq_nonneg L)]
  have h₂ : ρ*|b₁| ≤ 2*L :=
    mul_le_mul r b (abs_nonneg _) (by norm_num)
  have f := mul_le_mul_of_nonneg_left h₂ (mul_nonneg w nσ)
  have z := mul_le_mul_of_nonneg_right g p.le
  have a : 0 < |b₁| := by linarith only [p,l]
  have c := mul_le_mul b v u p.le
  have sp : 0 ≤ s := by linarith only [p,tiny]
  rw [mul_assoc 2,Nesting.direction t] at test
  have sqb := pow_le_pow_left₀ a.le b 2
  rw [sq_abs] at sqb
  apply le_of_mul_le_mul_right _ a
  linarith only [test,h₁,f,z,c,h,mul_le_mul_of_nonneg_left tiny p.le,
    mul_le_mul_of_nonneg_left l sp,mul_le_mul_of_nonneg_left q (sq_nonneg b₁),
    sqb,sq_pos_of_pos p]

end
end Voronoi.Widths
