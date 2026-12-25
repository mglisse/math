import Voronoi.TrailRows.Jump

/-!
# For a long pair the assigned scale is the diameter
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

theorem diameter (m₀ : e ∈ E) (i) :
    assigned T (Tilted.scale S) i e = S.d (T.X i e) :=
  if_neg (show ¬ Powers.ShortAt S (T.X i e) (T.l e).1 (T.l e).2 from
    (v.use e m₀ i).span.not_gt)

theorem close_long (m₀ : e ∈ E) (i) :
    ∀ z, z = (T.l e).1 ∨ z = (T.l e).2 → dist (S.Q (T.X i e) z) (Y e) ≤ 2*S.d (T.X i e) := by
  rw [← v.diameter m₀ i]
  exact v.both m₀ i

theorem uniform (meas : Paths.Measurements S p q₀) (h : 1 ≤ m) (m₀ : e ∈ E) (lt : i ≤ j) :
    r₁ (T.X i e) ≤ 450*r₁ (T.X j e) := by
  have hi := v.mono m₀ lt
  rw [v.diameter m₀ i,v.diameter m₀ j] at hi
  have a := v.use e m₀ i
  have b := v.use e m₀ j
  refine Leaps.root_le meas a b (Leaps.limit meas a b hi ?_) h
  intro z g
  linarith only [dist_triangle (S.Q (T.X i e) z) (Y e) (S.Q (T.X j e) z),
    dist_comm (S.Q (T.X j e) z) (Y e),v.close_long m₀ i z g,v.close_long m₀ j z g,hi]

end Marked

end
end Voronoi.TrailRows
