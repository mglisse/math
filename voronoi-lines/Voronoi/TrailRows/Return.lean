import Voronoi.TrailRows.Walk

/-!
# Return for a long pair with an arbitrary fixed root exponent
-/

namespace Voronoi.TrailRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {p q₀ D₁ r₁ : Finset S.label → ℝ} {g : Frame R3} {P₀ : Stations.Data S.label}
variable {guard₀ : Finset S.label → S.label → S.label → Prop} {o₀ : S.label → S.label → Bool}

theorem long_returns (meas : Paths.Measurements S p q₀) (h : 1 ≤ m) :
    Returns S (Leaps.upper S r₁) (Leaps.Long S p r₁ m) q₀ (2*m) := by
  intro Z β n L V E T Y H v e m₀ i j gap
  rw [v.diameter m₀ j]
  refine le_trans ?_ (v.accumulate meas h m₀ m gap.le)
  have w : (10:ℝ)^25 ≤ (10^25)^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10^25) h
  unfold Tilted.start
  rw [mul_pow,mul_assoc,←Leaps.pressure_eq meas (v.use e m₀ i)]
  exact mul_le_mul_of_nonneg_right w (meas.pt _ (v.use e m₀ i).hit.mem).le

end
end Voronoi.TrailRows
