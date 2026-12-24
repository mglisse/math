import Voronoi.Precision.Bands

/-!
# Powers of a common ratio
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}

/-- The extra factor in the length at the top of a path. -/
def stretch (m n : ℕ) := ceiling (n+2*m+100)

theorem base (n : ℕ) : 2 ≤ ceiling n :=
  le_self_pow₀ (by norm_num) (by positivity)

theorem pos (n : ℕ) : 0 < ceiling n := zero_lt_one.trans_le (one_le_ceiling n)

theorem inc : StrictMono ceiling := by
  intro i j h
  exact pow_lt_pow_right₀ (by norm_num) (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h)

theorem large (n : ℕ) : 10^25 * ceiling n < ceiling (n+10) := by
  have h : (10:ℝ)^25 < (2:ℝ)^127 := by norm_num
  have t := h.trans_le (pow_le_pow_left₀ (by norm_num) (base n) 127)
  calc
    _ < ceiling n ^ 127 * ceiling n := mul_lt_mul_of_pos_right t (pos _)
    _ = ceiling (n+7) := by
      rw [← pow_succ,ceiling,ceiling,pow_add (2:ℕ) n 7,pow_mul]
      rfl
    _ ≤ _ := inc.monotone (by omega)

theorem above (m n) : 10^25 * ceiling (n+m) < stretch m n :=
  (large _).trans_le (inc.monotone (by omega))

theorem thick (m n) : 1 ≤ stretch m n := one_le_ceiling _

theorem jump (m n) : 10^25 * ceiling (n+m+10+m) < stretch m n :=
  (large _).trans_le (inc.monotone (by omega))

theorem price (m n) : 10^25 * (ceiling (n+m)*stretch m n) < ceiling (n+2*m+111) := by
  have d : ceiling (n+m) ≤ stretch m n := inc.monotone (by omega)
  calc
    _ ≤ 10^25 * (stretch m n*stretch m n) := by
      gcongr
      exact zero_le_one.trans (thick ..)
    _ = 10^25 * ceiling (n+2*m+100+1) := by rw [twice,sq,stretch]
    _ < _ := large (n+2*m+100+1)

end
end Voronoi.Powers
