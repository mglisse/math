import Voronoi.RadialMoves.Group
import Voronoi.OpenRays.Graph

/-!
# The cost of separated motions from varying anchors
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

def Test (d L h n J : ℕ) (ε : ℝ) :=
  ∀ {S : Sample R3 (some d)} {Z β : Type} [Fintype Z] {m : ℕ}
    {T : Table S Z m} {V : Bool → Z → β} {E : Finset Z} {Y : Z → R3},
    LocalKeys.Size Z h → Moves T V E L Y ε → n ≤ m → ThinAt V E J

/-- At sufficiently separated radial scales, the row budget is polynomial
and the cost is singly exponential in log-star. The anchors can depend on
the edges. No radius or angle condition is required. -/
theorem estimate :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d L, ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ h, Test d L h (x h) (y h) ε := by
  obtain ⟨ε,cfg⟩ := Narrow.choose (le_refl 1)
  obtain ⟨k,⟨u⟩⟩ := LocalTilt.net (div_pos cfg.pos (by norm_num : (0:ℝ) < 16))
  obtain ⟨m,paths⟩ := LinearSlice.finite_paths
  refine ⟨ε,cfg.pos,?_⟩
  intro d L
  obtain ⟨b,_,test⟩ := OpenRays.graph d
  refine ⟨_,_,poly d m k b,single d m k b L,?_⟩
  intro h S Z β _ n T V E Y size p many
  exact groups cfg u p size paths test many

end
end Voronoi.RadialMoves
