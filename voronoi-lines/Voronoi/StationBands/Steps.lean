import Voronoi.StationBands.Far

/-!
# Converting turns to advances at local stations
-/

namespace Voronoi.StationBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}
variable {s₁ : Bool} {x₀ y₀ : S.label}

theorem shifted_seen (p : Seen T V E L) (O : R3) :
    Seen (StationStars.move T O) V E L :=
  ⟨p.copies,fun _ m => shifted O (p.core _ m),fun _ m i => shifted O (p.outer _ m i)⟩

theorem shifted_caps (p : Caps S f) (O : R3) :
    Caps (S.inUnits O one_pos) f := by
  refine ⟨p.direction,?_⟩
  intro X m l h
  rw [Guard.normal_shift]
  exact p.near _ m _ h

theorem advance (p : Front T V E L w f G δ) (m : e ∈ E) (u : z ∈ E)
    (eq : V false e = V false z) (lt : i < j) (q : Close T O s i e) :
    Advance (S.inUnits O one_pos) f (T.X i e) (T.l e).1 (T.l e).2 (T.X j z) := by
  have a := p.left _ m _ u eq _ _ lt
  have h : (T.l z).1 = (T.l e).1 := p.copies.fixed false u m eq.symm
  rw [h] at a
  have y := p.outer _ m i
  have low := p.high _ y.mem
  have f₀ := q.far.short
  have r : (S.inUnits O one_pos).r (T.X i e) = S.r (T.X i e) := div_one _
  have d : (S.inUnits O one_pos).d (T.X i e) = S.d (T.X i e) := div_one _
  rw [d] at f₀
  constructor
  · unfold Stations.value
    rw [Guard.normal_shift,Guard.normal_shift]
    exact a.turn
  rw [r]
  unfold Stations.value
  rw [Guard.normal_shift,Guard.normal_shift]
  have z := a.margin
  unfold Stations.value at z
  linarith only [f₀,low,z,S.positive_d _ y.mem]

end
end Voronoi.StationBands
