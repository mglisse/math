import Voronoi.TopPins.Restrict

/-!
# Interchanging the two roles on the tested pair
-/

namespace Voronoi.TopPins

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

theorem swapped (p : Tight T V E L D₁ w Y H) (sym : ∀ i x y, w i x y = w i y x) :
    Tight (swap T) (flip V) E L D₁ w Y H := by
  let w' := fun i x y => w i y x
  have eq : w = w' := funext fun _ => funext fun _ => funext fun _ => sym _ _ _
  rw [eq]
  refine ⟨⟨⟨AnchorRows.bounded p.copies,fun _ m => (p.core _ m).symm,
    fun _ m i => (p.outer _ m i).symm⟩,p.start,p.other,?_,fun a => p.close (!a),
    fun a => p.later (!a),?_⟩,p.base,fun a => p.across (!a)⟩
  · intro e m i a
    cases a
    · exact p.near e m i true
    exact p.near e m i false
  intro e m i
  obtain ⟨a,h⟩ := p.stays e m i
  cases a
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

theorem assigned_swap (sym : ∀ i x y, w i x y = w i y x) :
    assigned (swap T) w i e = assigned T w i e :=
  sym _ _ _

end
end Voronoi.TopPins
