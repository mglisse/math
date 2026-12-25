import Voronoi.TopWalk.Base

/-!
# Comparing observations at a common vertex
-/

namespace Voronoi.TopWalk

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

namespace Fixed
variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem neighbors (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z)
    (lo : 4 < i.val) (j : Fin n) :
    10*‖contact T j z false-contact T i e false‖ ≤ S.d (T.X i e) := by
  have v := p.pin_close (StationRows.one (a:=false) m m rfl) i lo
  have w := p.pin_close (StationRows.one u m h.symm) j lo
  have x := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T j z false)
    (contact T i e false) (Y e)) p.positive.le
  rw [← dist_eq_norm]
  linarith only [v,w,x,dist_nonneg (x:=contact T j z false) (y:=contact T i e false),
    mul_le_mul_of_nonneg_right p.big
    (dist_nonneg (x:=contact T j z false) (y:=contact T i e false))]

theorem near_core (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (i : Fin n)
    (lo : 4 < j.val) (o) (l : 2*G ≤ H) :
    G*dist (contact T i e false) (T.Q z o) ≤ t₁ (T.X j e) := by
  have v := p.pin_close (StationRows.one (a:=false) m m rfl) i lo
  have w := p.initial_close (StationRows.one u m h.symm) lo o
  have x := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T i e false)
    (T.Q z o) (Y e)) p.positive.le
  linarith only [v,w,x,p.high m j,
    mul_le_mul_of_nonneg_right l (dist_nonneg (x:=contact T i e false) (y:=T.Q z o))]

end Fixed

end
end Voronoi.TopWalk
