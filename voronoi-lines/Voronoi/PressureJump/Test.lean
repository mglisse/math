import Voronoi.PressureJump.Skip

/-!
# A constant size test for repetitions of a specified short pair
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

theorem test (cfg : StationRows.Setup d b J H G δ) (pc : c ≤ δ)
    (ready : Powers.Ready S (Tilted.start q₀) (Tilted.scale S) c ε η R p q₀ P₀)
    (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o') (L : ℕ) :
    PinTest S (fun _ => 0) (assignedLength F₀ x₀ y₀) H L
      (ShortCore.span (TopPins.slots b) 0) (TopPins.cost b J L) := by
  intro Z β _ V E T Y h
  have a := fixed d₀ h ready.measured (by linarith only [cfg.big])
  obtain ⟨t,_,s⟩ := ShortCore.sample (b:=TopPins.slots b) (k:=0)
  exact TopPins.count cfg pc ready L (a.skip d₀ (t:=t) s)

end
end Voronoi.PressureJump
