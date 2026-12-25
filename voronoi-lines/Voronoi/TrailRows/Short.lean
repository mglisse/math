import Voronoi.TrailRows.Test

/-!
# Information at a single short pair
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

def Brief (S : Sample R3 (some d)) (p D₁ : Finset S.label → ℝ)
    (g : Frame R3) (o₀ : S.label → S.label → Bool) (I : Finset S.label) (u v : S.label) :=
  Leaps.Entry S p D₁ g o₀ I u v ∧ Powers.ShortAt S I u v

namespace Marked

variable (v : Marked T V E L D₁ (Brief S p D₁ g o₀) Y H)
include v

theorem short (m₀ : e ∈ E) (i) :
    assigned T (Tilted.scale S) i e = ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2 :=
  if_pos (v.use e m₀ i).2

theorem row (m₀ : e ∈ E) (i) :
    Leaps.Row S p D₁ (Y e) (T.X i e) (T.l e).1 (T.l e).2 := by
  refine (v.use e m₀ i).1.row ?_
  rw [← v.short m₀ i]
  exact v.both m₀ i

theorem at_short (m₀ : e ∈ E) (lt : i < j) :
    D₁ (T.X i e) ≤ ShortPairs.length S (T.X j e) (T.l e).1 (T.l e).2 :=
  (v.pass m₀ lt).trans_eq (v.short m₀ j)

end Marked

end
end Voronoi.TrailRows
