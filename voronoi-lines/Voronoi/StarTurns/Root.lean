import Voronoi.StarSelect.Price
import Voronoi.StationSeries.Walk

/-!
# A turn at the observation itself when the second radius is large
-/

namespace Voronoi.StarTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows StationBands StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {a₀ w : Finset S.label → ℝ} {f : Frame R3} {code : Finset S.label → S.label → Bool}
variable {τ : Bool} {T₀ : Table S Z (ShortCore.span b 5)} {t₀ : Fin b ↪o Fin (ShortCore.span b 5)}

open Breadth Paths

/-- Only the factor of a million in the radii will be used. No
condition on the gaps between the occupied radius bands is needed. -/
structure Plan (S : Sample R3 (some d)) (w : Finset S.label → ℝ) (δ : ℝ)
    (f : Frame R3) (code : Finset S.label → S.label → Bool) : Prop where
  caps : Stations.Caps S f
  cap : Common S δ
  align : Aligned S δ
  high : ∀ i ∈ S.M, 1000000000*S.d i ≤ w i
  turn : ∀ i ∈ S.M, ∀ x ∈ i, ∀ j ∈ S.M, x ∈ j →
    10*‖S.Q j x-S.Q i x‖ ≤ S.d i → 1000000*S.r i ≤ S.r j →
    Stations.Turn S i j x (Angular.axes f (code i x)) (w i)

theorem plan (p : Paths.Group S ξ 0 a₀ w) (a : ξ ≤ δ) (k : 1000000000*ξ ≤ 1) :
    ∃ f code, Plan S w δ f code := by
  obtain ⟨f,caps⟩ := Stations.caps p.dir p.cap (by linarith only [k])
  have prep (i) (m : i ∈ S.M) (x) (l : x ∈ i) :
      ∃ e : Bool, ∀ j ∈ S.M, x ∈ j → 10*‖S.Q j x-S.Q i x‖ ≤ S.d i →
        1000000*S.r i ≤ S.r j → Stations.Turn S i j x (Angular.axes f e) (w i) := by
    obtain ⟨W,v⟩ := Stations.probe p (by linarith only [k]) m x m l
    exact ⟨_,fun j h u t r => (Stations.self_link m l).compare v caps p h u t
      (.inl r) (.inr ⟨rfl,le_rfl⟩)⟩
  choose! code h using prep
  refine ⟨f,code,caps,fun _ m _ b _ n _ l => (p.cap _ m _ b _ n _ l).trans a,
    fun _ m _ b _ n _ l => (p.dir _ m _ b _ n _ l).trans a,?_,h⟩
  intro i m
  rw [p.size _ m]
  have z : 1000000000*a₀ i ≤ 1 := by linarith only [p.small _ m,k]
  linarith only [mul_le_mul_of_nonneg_left z (p.pt _ m).le]

end
end Voronoi.StarTurns
