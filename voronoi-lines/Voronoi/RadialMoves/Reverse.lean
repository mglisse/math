import Voronoi.RadialMoves.Slabs

/-!
# Transfer from a common code to opposite rays
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

variable {B' : Bool → R3}

theorem opposed (cfg : Narrow C ε)
    (p : Moves T V E L Y ε) (r : Pair T E Y ε B')
    (q : ∀ a, ‖B' a-side (B' false) a‖ ≤ ε/2) :
    Rays T V E L (B' false) (step T Y) ε := by
  refine ⟨p.toSeen,r.unit false,cfg.tiny,?_⟩
  intro a e m z l eq i j lt o b
  have d := p.pos _ l j b
  have h := p.close a _ m _ l eq i j lt o b
  have c : ‖dir T Y j z b-side (B' false) b‖ ≤ 3*ε/4 := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (dir T Y j z b) (B' b)
      (side (B' false) b),r.near _ l j b,q b,cfg.pos]
  refine ⟨d,?_⟩
  have v : step T Y j z b • dir T Y j z b = contact T j z b-Y z :=
    (Frame.dir_eq d).symm
  rw [show contact T j z b-contact T i e o-step T Y j z b • side (B' false) b =
    step T Y j z b • (dir T Y j z b-side (B' false) b) - (contact T i e o-Y z) by
      rw [smul_sub,v]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg d.le]
  linarith only [mul_le_mul_of_nonneg_left c d.le,h,mul_pos cfg.pos d]

def Ready (d b : ℕ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ}
    {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z}
    {U : R3} {w : Fin n → Z → Bool → ℝ} {ε : ℝ},
    Rays T V E L U w ε → Cap T E → b ≤ n → ThinAt V E (OpposedRows.fee L)

theorem one [Fintype Z] (cfg : Narrow C ε) (p : Moves T V E L Y ε)
    (r : Pair T E Y ε B') (cap : Cap T E)
    (size : LocalKeys.Size Z h) (paths : LinearSlice.Paths m) (test : Ready d b)
    (many : b+SlabWalk.required d m h ≤ n) :
    ThinAt V E (OpposedRows.fee L+bill d m L h) := by
  rcases split r.unit cfg.pos with ⟨W,a,w⟩|q
  · exact Log.Cut.Overlap.Thin.mono (positive p r a w cfg.pos size paths (by omega)) (Nat.le_add_left ..)
  have z := opposed cfg p r q
  exact Log.Cut.Overlap.Thin.mono (test z cap (by omega)) (Nat.le_add_right ..)

end
end Voronoi.RadialMoves
