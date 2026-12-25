import Voronoi.TurnDecay.Data

/-!
# A later scale is bounded by the gap between two earlier points
-/

namespace Voronoi.TurnDecay

open Finset Exponent
open scoped Classical
noncomputable section

variable {n m b L : ℕ} {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {i j k l : Fin n} {a : Bool} {K G M A B R ε δ : ℝ}
variable {P : Fin n → Z → R3} {w : Fin n → Z → ℝ} {t : Fin b ↪o Fin n}

namespace Data
variable (p : Data V E P w K)
include p

theorem ratio (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : i < j)
    (last : j < k) : w j z ≤ 2*K^2*w i e := by
  have x := norm_sub_le_norm_sub_add_norm_sub (P j z) (P i e) (P k z)
  rw [norm_sub_rev (P j z) (P i e)] at x
  have h : ‖P j z-P k z‖ ≤ 2*K*w i e := by
    linarith only [x,p.upper _ _ m _ u eq _ _ lt,p.upper _ _ m _ u eq _ _ (lt.trans last)]
  linarith only [p.lower false _ u _ u rfl _ _ last,
    mul_le_mul_of_nonneg_left h p.positive.le]

theorem bound (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : i < j) (last : j < k) (s : i < l) :
    w j z ≤ 2*K^3*‖P i e-P l e‖ := by
  have r := mul_le_mul_of_nonneg_left (p.lower false _ m _ m rfl _ _ s)
    (by positivity : 0 ≤ 2*K^2)
  linarith only [r,p.ratio m u eq lt last]

theorem short (m : e ∈ E) (l : z ∈ E) (eq : V a e = V a z)
    (lt : i < j) : ‖P j e-P j z‖ ≤ 2*K*w i e := by
  linarith only [norm_sub_le_norm_sub_add_norm_sub (P j e) (P i e) (P j z),
    p.nearby m lt.le,p.upper _ _ m _ l eq _ _ lt]

end Data

end
end Voronoi.TurnDecay
