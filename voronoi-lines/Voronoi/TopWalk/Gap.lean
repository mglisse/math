import Voronoi.TopWalk.Neighbors

/-!
# Comparing the pressure and the later chord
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

theorem long (m : e ∈ E) (lo : 4 < i.val) (lt : i < j) :
    10000000000000000*S.d (T.X i e) ≤ ‖contact T j e true-contact T j e false‖ := by
  have r := p.outer _ m i
  have t := p.neighbors (a:=false) m m rfl lo j
  have u : ‖contact T j e false-contact T i e false‖ ≤ S.d (T.X i e) := by
    linarith only [t,S.positive_d _ r.mem]
  rw [← show (10:ℝ)^16 = 10000000000000000 by norm_num]
  exact p.ready.limits.grow r (p.outer _ m j) u (p.across false _ m _ m rfl _ _ lt)

theorem pressure (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (lt : i < j) :
    1000000000000000000*t₁ (T.X i e) ≤ t₁ (T.X j z) := by
  have mi := (p.outer _ m i).mem
  linarith only [p.ready.limits.high mi,p.ready.measured.pt _ mi,p.across _ _ m _ u h _ _ lt,
    p.low u j,p.high u j]

theorem length (m : e ∈ E) (lo : 4 < i.val) (lt : i < j) :
    10000000000000000*S.d (T.X i e) ≤ StationBands.len T j e := by
  rw [StationBands.len,dist_eq_norm]
  exact p.long m lo lt

theorem short (m : e ∈ E) (i) : StationBands.len T i e ≤ S.d (T.X i e) :=
  have y := p.outer _ m i
  (S.s.mark _ y.mem).spread _ y.right _ y.left

end Fixed

end
end Voronoi.TopWalk
