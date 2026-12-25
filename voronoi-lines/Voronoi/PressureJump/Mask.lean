import Voronoi.PressureJump.Active

/-!
# Changing the assigned length outside the observed pairs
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

theorem change {w' : Finset S.label → S.label → S.label → ℝ}
    (v : Tight T V E L p w Y H)
    (init : ∀ ⦃e⦄, e ∈ E → initial T w e = initial T w' e)
    (step : ∀ ⦃e⦄, e ∈ E → ∀ i, assigned T w i e = assigned T w' i e) :
    Tight T V E L p w' Y H := by
  refine ⟨⟨v.toSeen,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro e m i
    rw [← init m,← step m]
    exact v.start e m i
  · intro e m
    rw [← init m]
    exact v.base e m
  · intro e m i a
    rw [← step m]
    exact v.near e m i a
  · exact fun a e m z u h i => (v.close a e m z u h i).trans_eq (step m i)
  · intro a e m z u h i j lt
    rw [← step m i,← step u j]
    exact v.later a e m z u h i j lt
  · intro e m i
    obtain ⟨a,r⟩ := v.stays e m i
    exact ⟨a,fun j => (r j).trans_eq (step m j)⟩
  · intro e m
    rw [← init m]
    exact v.other e m
  exact fun a e m z u h i j lt => (v.across a e m z u h i j lt).trans_eq (step u j)

end
end Voronoi.PressureJump
