import Voronoi.RadialMoves.Positive

/-!
# The aligned part uses the local plane estimate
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

variable (p : Moves T V E L Y ε) (r : Pair T E Y ε B') (u : ‖U‖ = 1)
    (q : ∀ a, ε/4 ≤ inner ℝ (B' a) U)
variable (pe : 0 < ε)
include p r u q pe

theorem positive [Fintype Z] (size : LocalKeys.Size Z h) (paths : LinearSlice.Paths m)
    (many : SlabWalk.required d m h ≤ n) : ThinAt V E (bill d m L h) := by
  obtain ⟨t,gap⟩ := SlabWalk.layers (b:=PlaneCopies.count d m h) (k:=distance h) many
  refine slabs (p.toSeen.pick t) u paths le_rfl size ?_
  intro x y g i j lt b c
  exact walk p r u q pe (i:=t i) (j:=t j) g (gap lt) b c

end
end Voronoi.RadialMoves
