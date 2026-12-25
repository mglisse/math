import Voronoi.StarTurns.Sample

/-!
# The long chord dominates the positional errors and earlier chords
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

theorem compare (m : z ∈ E) (h : H*M ≤ S.d (T.X j z)) : 1000*M < len T j z := by
  apply lt_of_lt_of_le _ (p.chord _ m j)
  apply lt_of_mul_lt_mul_left _ p.height.le
  linarith only [h,p.pos m j,mul_le_mul_of_nonneg_right p.margin (p.pos m j).le]

theorem length (m : e ∈ E) (i) : len T i e ≤ S.d (T.X i e) := by
  have t := p.outer _ m i
  rw [len,dist_eq_norm]
  exact Aspect.span t.mem t.left t.right

theorem jump (u : Walk V E e 4 z) (gap : i.val+5+1 < j.val) :
    100*len T i e < len T j z := by
  let l : Fin n := ⟨i.val+5,by omega⟩
  have t : H*dist (Y e) (Y e) ≤ S.d (T.X i e) := by
    rw [dist_self,mul_zero]
    exact (p.pos u.root _).le
  have r := (StationSeries.along p.toSeries p.narrow u (i:=i) (j:=l)
    (Nat.lt_succ_self _) t).1
  have l₀ : l < j := Fin.lt_def.mpr (by unfold l; dsimp; omega)
  have f : len T i e ≤ S.d (T.X l z) := by linarith only [p.length u.root i,p.pos u.root i,r]
  have z₀ := p.compare u.last ((mul_le_mul_of_nonneg_left f p.height.le).trans
    (p.later false _ u.last _ u.last rfl _ _ l₀))
  linarith only [z₀,show 0 ≤ len T i e from dist_nonneg]

end Trace

end
end Voronoi.StarTurns
