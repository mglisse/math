import Voronoi.PressureJump.Return

/-!
# Restoring the upper scale on every other row
-/

namespace Voronoi.PressureJump

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows SpatialTree
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀}
variable {F₀ : Finset ↥S.M} {p q₀ : Finset S.label → ℝ}
variable {x₀ y₀ z₀ : ↥S.M → S.label} {u₀ : ↥S.M → Node f}
variable {r₀ : ↥S.M → ℤ} {b₀ : ↥S.M → ℕ} {g : Frame R3} {o' : Bool}
variable {P₀ : Stations.Data S.label} {w : Finset S.label → S.label → S.label → ℝ}

namespace Fixed
variable (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
variable (v : Fixed T V E L p q₀ F₀ x₀ y₀ Y H)
include v
include d₀

theorem skip (gap : ∀ ⦃i j⦄, i < j → (t i).val+1 < (t j).val) :
    Tight (T.pick t) V E L (Tilted.start q₀) (Tilted.scale S) Y H := by
  have f := TopPins.restrict v.toTight (Subset.refl E) t
  exact ⟨f.toPinned,f.other,fun _ _ m _ u eq i j lt =>
    v.relay d₀ (T:=T) (i:=t i) (j:=t j) m u eq (gap lt)⟩

end Fixed

end
end Voronoi.PressureJump
