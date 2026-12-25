import Voronoi.RaySteps.Rows

/-!
# Constant density for opposite moving rays with a transverse pair
-/

namespace Voronoi.RaySteps

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}

/-- An empty table is harmless. Otherwise, two rows suffice to
choose a frame and every other subsequent row suffices for growth. -/
theorem graph (d : ℕ) :
    ∃ b, 0 < b ∧ ∀ {S : Sample R3 (some d)} {Z β : Type} {L n : ℕ}
      {T : Table S Z n} {V : Bool → Z → β} {E : Finset Z}
      {U : R3} {w : Fin n → Z → Bool → ℝ} {ε : ℝ},
      Rays T V E L U w ε → Bounds T V E → Cap T E → b ≤ n → ThinAt V E (OpposedRows.fee L) := by
  obtain ⟨b,_,h⟩ := OutwardRows.graph d
  refine ⟨ShortCore.span b 0+2,by omega,?_⟩
  intro S Z β L n T V E U w ε p g c many
  rcases E.eq_empty_or_nonempty with l|⟨e,m⟩
  · rw [l]
    exact Nat.zero_le _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨f,eq,hi⟩ := p.frame m (show i < j from Nat.zero_lt_one) c
  obtain ⟨t,z,s⟩ := g.jump (show ShortCore.span b 0 ≤ n by omega)
  exact h (p.toSeen.pick t) (p.local_of hi eq z s) le_rfl

end
end Voronoi.RaySteps
