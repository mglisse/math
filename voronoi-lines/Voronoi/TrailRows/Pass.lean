import Voronoi.TrailRows.Both

/-!
# A second step buys an arbitrary fixed margin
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

variable (v : Marked T V E L D₁ guard₀ Y H)
include v

theorem mono (m₀ : e ∈ E) (lt : i ≤ j) :
    assigned T (Tilted.scale S) i e ≤ assigned T (Tilted.scale S) j e := by
  rcases lt.eq_or_lt with q|q
  · rw [q]
  exact (le_mul_of_one_le_left (v.positive m₀ i).le
    (by linarith only [v.high] : 1 ≤ H)).trans (v.later false e m₀ e m₀ rfl i j q)

theorem pass (m₀ : e ∈ E) (lt : i < j) : D₁ (T.X i e) ≤ assigned T (Tilted.scale S) j e :=
  v.across false e m₀ e m₀ rfl i j lt

theorem margin (m₀ : e ∈ E) (lt : i.val+1 < j.val) :
    10^30*D₁ (T.X i e) ≤ assigned T (Tilted.scale S) j e := by
  let l : Fin n := ⟨i.val+1,lt_trans lt j.isLt⟩
  have g : i < l := Nat.lt_succ_self _
  have f : l < j := lt
  exact (mul_le_mul_of_nonneg_left (v.pass m₀ g) (by norm_num : (0:ℝ) ≤ 10^30)).trans
    ((mul_le_mul_of_nonneg_right v.high (v.positive m₀ l).le).trans (v.later false e m₀ e m₀ rfl l j f))

end Marked

end
end Voronoi.TrailRows
