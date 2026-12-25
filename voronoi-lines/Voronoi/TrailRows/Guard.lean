import Voronoi.PressureJump.Test
import Voronoi.Leaps.Walk
import Voronoi.Leaps.Skip

/-!
# Keeping a condition on every observed pair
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

def mask (S : Sample R3 (some d)) (A : Finset S.label → S.label → S.label → Prop)
    (I : Finset S.label) (x y : S.label) : ℝ :=
  if A I x y then Tilted.scale S I x y else 0

theorem used (a : S.Hit I r r')
    (h : dist (S.Q I r) O ≤ K*mask S guard₀ I r r')
    (l : dist (S.Q I r') O ≤ K*mask S guard₀ I r r') : guard₀ I r r' := by
  by_contra no
  rw [mask,if_neg no,mul_zero] at h l
  exact ContactOrder.different a ((dist_le_zero.mp h).trans (dist_le_zero.mp l).symm)

structure Marked (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (p : Finset S.label → ℝ) (A : Finset S.label → S.label → S.label → Prop)
    (Y : Z → R3) (H : ℝ) : Prop extends Tight T V E L p (Tilted.scale S) Y H where
  high : 10^30 ≤ H
  use : ∀ e ∈ E, ∀ i, A (T.X i e) (T.l e).1 (T.l e).2

theorem mark (v : Tight T V E L D₁ (mask S guard₀) Y H) (h : 10^30 ≤ H) :
    Marked T V E L D₁ guard₀ Y H := by
  have step (e) (m₀ : e ∈ E) (i) : guard₀ (T.X i e) (T.l e).1 (T.l e).2 := by
    have r (a) : dist (contact T i e a) (Y e) ≤ 7*assigned T (mask S guard₀) i e :=
      (dist_eq_norm ..).trans_le (v.near e m₀ i a)
    exact used (v.outer e m₀ i) (r false) (r true)
  refine ⟨PressureJump.change v ?_ ?_,h,step⟩
  · intro e m₀
    exact if_pos (used (v.core e m₀) (v.base e m₀) (v.other e m₀))
  exact fun _ m₀ i => if_pos (step _ m₀ i)

end
end Voronoi.TrailRows
