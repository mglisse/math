import Voronoi.PressureJump.Mask

/-!
# Pinned short pairs before comparing their pressure scales
-/

namespace Voronoi.PressureJump

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps NodeRows TopRows SpatialTree
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {X₀ : Finset R3} {f : SpatialTree.Levels X₀}
variable {F₀ : Finset ↥S.M} {p q₀ : Finset S.label → ℝ}
variable {x₀ y₀ z₀ : ↥S.M → S.label} {u₀ : ↥S.M → Node f}
variable {r₀ : ↥S.M → ℤ} {b₀ : ↥S.M → ℕ} {g : Frame R3} {o' : Bool}
variable {P₀ : Stations.Data S.label} {w : Finset S.label → S.label → S.label → ℝ}

structure Fixed (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (L : ℕ)
    (p q : Finset S.label → ℝ) (A : Finset ↥S.M) (x y : ↥S.M → S.label)
    (Y : Z → R3) (H : ℝ) : Prop
    extends Tight T V E L (fun _ => 0) (Tilted.scale S) Y H where
  measured : Paths.Measurements S p q
  high : 201 ≤ H
  use : ∀ e ∈ E, ∀ i, Annular.Used A x y (T.X i e) (T.l e).1 (T.l e).2
  size : ∀ e ∈ E, ∀ i,
    assigned T (Tilted.scale S) i e = ShortPairs.length S (T.X i e) (T.l e).1 (T.l e).2

variable (d₀ : Markers.Column S p q₀ F₀ k b₀ r₀ x₀ y₀ z₀ u₀ g o o')
variable (v₀ : Tight T V E L (fun _ => 0) (assignedLength F₀ x₀ y₀) Y H)
include d₀ v₀

theorem fixed (p₁ : Paths.Measurements S p q₀) (h : 201 ≤ H) :
    Fixed T V E L p q₀ F₀ x₀ y₀ Y H :=
  ⟨PressureJump.change v₀ (fun _ m => initial_eq d₀ v₀ m) (fun _ m i => (actual d₀ v₀ m i).1),p₁,h,
    fun _ m => active v₀ m,fun _ m i => (actual d₀ v₀ m i).2⟩

end
end Voronoi.PressureJump
