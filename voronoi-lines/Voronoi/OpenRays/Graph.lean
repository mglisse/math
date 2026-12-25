import Voronoi.OpenRays.Small

/-!
# Opposite motions at arbitrary radii
-/

namespace Voronoi.OpenRays

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps TiltedLevel CenterSlice
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}
variable {r s : Fin (S.k+2)}

/-- No ordering of radii and no angle hypothesis on the lines. -/
theorem graph (d : ℕ) :
    ∃ b, 0 < b ∧ ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z}
      {U : R3} {w : Fin n → Z → Bool → ℝ} {ε : ℝ},
      Rays T V E L U w ε → Cap T E → b ≤ n → ThinAt V E (OpposedRows.fee L) := by
  obtain ⟨b,_,h⟩ := BeamRows.test d 0
  refine ⟨StationWalks.span (b+1) 4+2,by omega,?_⟩
  intro S Z β L n T V E U w ε p c many
  rcases E.eq_empty_or_nonempty with l|⟨e,m⟩
  · rw [l]
    exact Nat.zero_le _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨f,eq,hi⟩ := p.frame m (show i < j from Nat.zero_lt_one) c
  obtain ⟨t,q⟩ := pick p hi eq (show StationWalks.span (b+1) 4 ≤ n by omega)
  refine OutwardRows.six (p.toSeen.pick t) ?_
  intro F sub v r s ne colors
  exact ends h ((p.toSeen.pick t).sub sub) (q.sub sub) v ne colors

end
end Voronoi.OpenRays
