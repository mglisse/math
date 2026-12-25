import Voronoi.TopWalk.Long

/-!
# A return on the same pair rules out a large drop of radius
-/

namespace Voronoi.TopTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem radius (m : e ∈ E) (lo : 4 < i.val) (lt : i < j) :
    S.r (T.X i e) ≤ 2*S.r (T.X j e) := by
  have x := p.outer _ m i
  have y := p.outer _ m j
  have b := (Returns.rising p.ready.measured x y
    (p.ready.predict x.mem x.left (p.sign e m i)) (p.ready.predict y.mem y.left (p.sign e m j))
    (p.neighbors (a:=false) m m rfl lo j) (p.long m lo lt)).1
  have a₁ := S.positive_r _ x.mem
  have a₂ := S.positive_r _ y.mem
  rcases lt_trichotomy (Guard.band S (T.X i e)) (Guard.band S (T.X j e)) with z|z|z
  · linarith only [p.ready.board.bands _ x.mem _ y.mem z,
      mul_le_mul_of_nonneg_right p.ready.board.big a₁.le,a₁]
  · exact Breadth.within_band x.mem y.mem z
  linarith only [p.ready.board.bands _ y.mem _ x.mem z,
    mul_le_mul_of_nonneg_right p.ready.board.big a₂.le,a₂,b]

theorem start (m : e ∈ E) : T.D e ≤ S.r (T.C e) := by
  have x := p.core _ m
  have a := p.ready.board.cap _ x.mem _ x.right _ x.mem _ x.left
  have r := S.positive_r _ x.mem
  rw [Table.D,ShiftAngles.chord,dist_eq_norm,← Breadth.same_station x.mem]
  exact mul_le_of_le_one_right r.le (a.trans (by linarith only [p.ready.board.setup.tiny]))

end
end Voronoi.TopTurns
