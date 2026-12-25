import Voronoi.EqualBoxes.Band

/-!
# The alternative for an assigned diameter
-/

namespace Voronoi.EqualBoxes

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {K G D A c M H R : ℝ}
variable {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ}
variable {B η ε C : ℝ}
variable {D₀ : DiameterRows.Scheme d} {F₀ : Finset (Finset S.label)}

/-- A radius in a strictly higher band cannot have a contact very
near any contact of a mark with an enlarged assigned diameter. -/
def Protected (S : Sample R3 (some d)) (w : Finset S.label → ℝ) (η : ℝ) :=
  ∀ i ∈ S.M, S.d i ≠ w i → ∀ j ∈ S.M, Guard.band S i < Guard.band S j →
    ∀ x ∈ i, ∀ y ∈ j, η*w i < ‖S.Q j y-S.Q i x‖

theorem upper (key : Keys S w η B p) (law : Protected S w η) (m : I ∈ S.M)
    (l : I' ∈ S.M) (h : S.d I ≠ w I) (e : p I = p I') : Guard.band S I' ≤ Guard.band S I := by
  obtain ⟨x,u,y,v,g⟩ := key.witness _ m _ l e
  exact le_of_not_gt (fun b => g.not_gt (law _ m h _ l b _ u _ v))

theorem assigned (key : Keys S w η B p) (law : Protected S w η) (D₀ : DiameterRows.Scheme d)
    (sub : F₀ ⊆ S.M) (same : ∀ i ∈ F₀, p i = p I)
    (hi : ∀ i ∈ F₀, S.d i ≠ w i) (h L : ℕ) :
    Realizes F₀ (Guard.band S) R3 h L (DiameterRows.length D₀)
      (DiameterRows.cost D₀ L) D₀.K := by
  apply LocalBits.constant (0 : R3) (DiameterRows.pos D₀)
  intro i m j l
  have e := (same _ m).trans (same _ l).symm
  exact le_antisymm (upper key law (sub l) (sub m) (hi _ l) e.symm)
    (upper key law (sub m) (sub l) (hi _ m) e)

end
end Voronoi.EqualBoxes
