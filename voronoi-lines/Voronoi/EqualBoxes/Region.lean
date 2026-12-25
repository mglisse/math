import Voronoi.EqualBoxes.Thin

/-!
# A normal position for a box at its own scale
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

/-- The box center and scale are chosen independently for each piece.
The band to be distinguished remains in the original coordinates. -/
theorem region (v : Tall D₀ S) (p₀ : 0 < D)
    (u : ∀ i ∈ S.M, S.d i ∈ Set.Icc D (2*D))
    (near : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ 2*S.d i) :
    ∃ z, PoleRows.Region (S.inUnits O p₀) D₀.M z := by
  let T := S.inUnits O p₀
  have a (i) (m : i ∈ T.M) : T.d i ∈ Set.Icc (1:ℝ) 2 := normal_band p₀ (u _ m)
  obtain ⟨z,r⟩ := KeyNet.normals (S:=T) (by norm_num : (0:ℝ) < 2) (fun _ m => (a _ m).2)
  refine ⟨z,by linarith only [D₀.reset.size.large],r,fun _ m => v.above m p₀ (u _ m).1,a,?_⟩
  intro i m x l
  rw [norm_units,div_le_iff₀ p₀]
  linarith only [near _ m _ l,(u _ m).2,p₀]

theorem band (v : Tall D₀ S) (p₀ : 0 < D)
    (u : ∀ i ∈ S.M, S.d i ∈ Set.Icc D (2*D))
    (near : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ 2*S.d i) (h L : ℕ) :
    Realizes S.M (Guard.band S) R3 h L (DiameterRows.length D₀)
      (DiameterRows.cost D₀ L) D₀.K := by
  obtain ⟨z,r⟩ := region v p₀ u near
  exact ⟨z,DiameterRows.test D₀ r (v.scaled O p₀) h L,
    fun _ m _ l e => band_of_units p₀ r.net v.bands m l e⟩

end
end Voronoi.EqualBoxes
