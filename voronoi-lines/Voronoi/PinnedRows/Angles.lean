import Voronoi.PinnedRows.Height

/-!
# Adjacent turns and final normal differences
-/

namespace Voronoi.PinnedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}

namespace Fan
variable (p : Fan T V E L Y K G)
include p

theorem later_turn (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z) (lt : i < j)
    (last : j < l) (pa : 0 < A) (s : A*K^2 ≤ G) :
    A*turn T l j z ≤ turn T l i e := by
  apply le_of_mul_le_mul_left _ p.pk
  linarith only [mul_le_mul_of_nonneg_left (p.upper u last) (mul_pos p.pk pa).le,
    mul_le_mul_of_nonneg_right s (p.ring.pos _ u j).le,p.drop _ _ m _ u eq _ _ lt,
    p.low m (lt.trans last)]

theorem late_poles (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : i < j) (last : j < l) :
    G*‖normalAt T l e-normalAt T l z‖ ≤ 2*K*slope T i e := by
  have a₀ := p.drop false _ m _ m rfl _ _ lt
  have r := p.ring.short m u eq last
  linarith only [mul_le_mul_of_nonneg_left a₀ p.pk.le,mul_le_mul_of_nonneg_left r p.pg.le]

theorem close_turn (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (lt : i < j) (last : j < l) (s : 2*K^2 ≤ c*G) :
    ‖normalAt T l e-normalAt T l z‖ ≤ c*turn T l i e := by
  apply le_of_mul_le_mul_left _ p.pg
  linarith only [p.late_poles m u eq lt last,mul_le_mul_of_nonneg_left
    (p.low m (lt.trans last)) p.pk.le,mul_le_mul_of_nonneg_right s
    (p.positive m (lt.trans last)).le]

end Fan

end
end Voronoi.PinnedRows
