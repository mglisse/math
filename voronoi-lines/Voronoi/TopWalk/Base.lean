import Voronoi.TopWalk.Along

/-!
# Keeping the first contact and both initial contacts close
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

theorem base_scale (m : e ∈ E) (i) (o : Bool) :
    H*dist (T.Q e o) (Y e) ≤ assigned T w i e := by
  have v : dist (T.Q e o) (Y e) ≤ 3*initial T w e := by
    cases o
    · exact p.base e m
    exact p.other e m
  have a : 0 ≤ initial T w e := by linarith only [dist_nonneg.trans v]
  linarith only [mul_le_mul_of_nonneg_left v p.positive.le,
    mul_nonneg p.positive.le a,p.start e m i]

theorem initial_close (u : Walk V E e 4 z) (gap : 4 < j.val) (o) :
    H*dist (T.Q e o) (Y z) ≤ S.d (T.X j z) :=
  p.scale u gap (fun i => p.base_scale u.root i o)

theorem pin_close (u : Walk V E e 4 z) (i : Fin n) (gap : 4 < j.val) :
    H*dist (contact T i e false) (Y z) ≤ S.d (T.X j z) :=
  p.scale u gap (p.pin e u.root i)

end Fixed

end
end Voronoi.TopWalk
