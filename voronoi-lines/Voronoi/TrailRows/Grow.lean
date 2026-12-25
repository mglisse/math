import Voronoi.TrailRows.Long

/-!
# Each two later occurrences pay for a fixed power of the initial aspect ratio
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

theorem grow (m₀ : e ∈ E) (lo : i ≤ l) (hi : l.val+1 < j.val) :
    10^25*r₁ (T.X i e)*S.d (T.X l e) ≤ S.d (T.X j e) := by
  have b := v.use e m₀ l
  have k : 10^25*r₁ (T.X i e) ≤ 10^30*r₁ (T.X l e) := by
    linarith only [v.uniform meas hm m₀ lo,b.large]
  have z := v.margin m₀ hi
  rw [v.diameter m₀ j,Leaps.upper,←mul_assoc] at z
  exact (mul_le_mul_of_nonneg_right k (S.positive_d _ b.hit.mem).le).trans z

end Marked

end
end Voronoi.TrailRows
