import Voronoi.TrailRows.Grow

/-!
# A bounded sequence of long pair observations restores the upper scale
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

namespace Marked

variable (v : Marked T V E L (Leaps.upper S r₁) (Leaps.Long S p r₁ m) Y H)
include v
variable (meas : Paths.Measurements S p q₀) (hm : 1 ≤ m)
include meas hm

theorem accumulate (m₀ : e ∈ E) (q : ℕ) (g₀ : i.val + 2*q ≤ j.val) :
    (10^25*r₁ (T.X i e))^q*S.d (T.X i e) ≤ S.d (T.X j e) := by
  induction q generalizing j with
  | zero =>
    rw [pow_zero,one_mul,← v.diameter m₀ i,← v.diameter m₀ j]
    exact v.mono m₀ (by omega)
  | succ q ih =>
    let l : Fin n := ⟨i.val+2*q,by omega⟩
    have low : i ≤ l := by change i.val ≤ i.val+2*q; omega
    have high : l.val+1 < j.val := by change i.val+2*q+1 < j.val; omega
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (j:=l) le_rfl)
      (by linarith only [(v.use e m₀ i).large])).trans (v.grow meas hm m₀ low high)

end Marked

end
end Voronoi.TrailRows
