import Voronoi.StarTurns.Jumps

/-!
# Selecting the chord observations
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

namespace Trace
variable (p : Trace T V E L Y c H)
include p

theorem long (r : ∀ i, 5 < (t i).val) (s : ∀ ⦃i j⦄, i < j → (t i).val+5+1 < (t j).val) :
    StationBands.Long (T.pick t) V E Y :=
  ⟨fun _ _ h i j => p.compare h.last (p.across h (r j) (t i)),
   fun _ _ h j => p.compare h.last (p.base h (r j) true),
   fun _ _ h _ _ l => p.jump h (s l)⟩

theorem near_core (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (i o)
    (r : 5 < j.val) (q : Plan S w δ f code) (l : 2*G ≤ H) :
    G*dist (contact T i e false) (T.Q z o) ≤ w (T.X j e) := by
  have t := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T i e false)
    (T.Q z o) (Y e)) p.height.le
  linarith only [p.at_pin m i j,p.base (StationRows.one u m h.symm) r o,t,p.pos m j,
    q.high _ (p.outer _ m j).mem,mul_le_mul_of_nonneg_right l
      (dist_nonneg (x:=contact T i e false) (y:=T.Q z o))]

theorem sub (u : F ⊆ E) (t : Fin b ↪o Fin n) : Trace (T.pick t) V F L Y c H :=
  ⟨p.toSeries.restrict u t,p.big,p.margin,p.pin.pick u t,p.rise.pick u t,
    fun _ m i => p.chord _ (u m) (t i),fun _ m => p.short _ (u m)⟩

end Trace

end
end Voronoi.StarTurns
