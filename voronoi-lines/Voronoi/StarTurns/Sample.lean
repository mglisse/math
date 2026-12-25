import Voronoi.StarTurns.Stars

/-!
# Uniform control after four changes of edge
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

theorem scale (u : Walk V E e 4 z) (gap : 5 < j.val)
    (start : ∀ i, H*dist P (Y e) ≤ S.d (T.X i e)) :
    H*dist P (Y z) ≤ S.d (T.X j z) := by
  let r : Fin n := ⟨0,by omega⟩
  exact (StationSeries.along p.toSeries p.narrow u (i:=r) (j:=j)
    (by change 0+4 < j.val; omega) (start r)).2

theorem across (u : Walk V E e 4 z) (gap : 5 < j.val) (i) :
    H*dist (contact T i e false) (Y z) ≤ S.d (T.X j z) :=
  p.scale u gap (p.at_pin u.root i)

theorem base (u : Walk V E e 4 z) (gap : 5 < j.val) (o) :
    H*dist (T.Q e o) (Y z) ≤ S.d (T.X j z) :=
  p.scale u gap (fun i => p.at_core u.root i o)

theorem shift (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z)
    (gap : 5 < i.val) (j) :
    10*‖contact T j z false-contact T i e false‖ ≤ S.d (T.X i e) := by
  rw [← dist_eq_norm]
  have r := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T j z false)
    (contact T i e false) (Y e)) p.height.le
  linarith only [r,p.across (StationRows.one u m h.symm) gap j,p.at_pin m i i,
    mul_le_mul_of_nonneg_right p.big
      (dist_nonneg (x:=contact T j z false) (y:=contact T i e false)),p.pos m i]

end Trace

end
end Voronoi.StarTurns
