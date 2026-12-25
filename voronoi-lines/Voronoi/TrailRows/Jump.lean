import Voronoi.TrailRows.Short

/-!
# Three later occurrences of a short pair suffice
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

theorem short_returns (meas : Paths.Measurements S p q₀) (caps : Stations.Caps S g) :
    Returns S D₁ (Brief S p D₁ g o₀) q₀ 2 := by
  intro Z β n L V E T Y H v e m₀ i j gap
  let l : Fin n := ⟨i.val+1,by omega⟩
  let k : Fin n := ⟨i.val+2,by omega⟩
  have b : i < l := Nat.lt_succ_self _
  have z : l < k := Nat.lt_succ_self _
  have c₀ : k < j := gap
  have a₀ := (v.use e m₀ i).1
  have b₀ := (v.use e m₀ l).1
  have d₀ := (v.use e m₀ k).1
  have h := v.later false e m₀ e m₀ rfl l k z
  rw [v.short m₀ l,v.short m₀ k] at h
  have z₀ := (mul_le_mul_of_nonneg_right (by linarith only [v.high] : 201 ≤ H)
    (ShortPairs.length_pos b₀.hit).le).trans h
  obtain ⟨a,r⟩ := v.one m₀ k
  rw [v.short m₀ k] at r
  have jump := Leaps.pressure meas (v.row m₀ i) (v.row m₀ l) (v.row m₀ k) caps
    b₀.sign d₀.sign a₀.tiny (v.at_short m₀ b)
    ((v.at_short m₀ z).trans (d₀.thin.trans d₀.low)) z₀ r
  exact jump.le.trans (v.pass m₀ c₀)

end
end Voronoi.TrailRows
