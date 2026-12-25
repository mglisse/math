import Voronoi.TipView.Horizontal

/-!
# Length comparison for the horizontal approximation
-/

namespace Voronoi.TipView

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X X₀ N₀ : R3}

structure Tracks (X X₀ : R3) (R ξ : ℝ) : Prop where
  positive : 0 < R
  step : 0 < ‖X₀‖
  small : ξ ≤ 1/4
  pos : 0 < ξ
  bound : 16*‖X-R • X₀‖ ≤ ξ*R*‖X₀‖

namespace Tracks
variable (p : Tracks X X₀ R ξ)
include p

theorem error : ‖X-R • X₀‖ ≤ R*‖X₀‖/2 := by
  have t := mul_pos p.positive p.step
  linarith only [t,mul_le_mul_of_nonneg_right p.small t.le,p.bound]

theorem size : R*‖X₀‖ ≤ 2*‖X‖ ∧ ‖X‖ ≤ 2*R*‖X₀‖ := by
  have e := (abs_norm_sub_norm_le X (R • X₀)).trans p.error
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p.positive] at e
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,mul_pos p.positive p.step]

theorem nonzero : 0 < ‖X‖ :=
  pos_of_mul_pos_right ((mul_pos p.positive p.step).trans_le p.size.1) (by norm_num)

end Tracks

end
end Voronoi.TipView
