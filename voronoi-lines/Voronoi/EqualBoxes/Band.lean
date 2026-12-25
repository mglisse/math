import Voronoi.EqualBoxes.Region

/-!
# Equal positions with actual diameters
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

theorem actual (key : Keys S w η B p) (v : Tall D₀ S) (sub : F₀ ⊆ S.M) (pos : F₀.Nonempty)
    (same : ∀ i ∈ F₀, p i = p I) (law : ∀ i ∈ F₀, S.d i = w i) (h L : ℕ) :
    Realizes F₀ (Guard.band S) R3 h L (DiameterRows.length D₀)
      (DiameterRows.cost D₀ L) D₀.K := by
  obtain ⟨i,m,l⟩ := Finset.exists_min_image F₀ S.d pos
  have a (j) (n : j ∈ F₀) : S.d j ∈ Set.Icc (S.d i) (2*S.d i) := by
    refine ⟨l _ n,?_⟩
    rw [law _ m,law _ n]
    exact key.same _ (sub n) _ (sub m) ((same _ n).trans (same _ m).symm)
  have f (j) (n : j ∈ F₀) (x) (u : x ∈ j) :
      dist (S.Q j x) (p I).1 ≤ 2*S.d j := by
    rw [← same _ n,law _ n]
    exact key.near _ (sub n) _ u
  exact band (v.sub sub) (S.positive_d _ (sub m)) a f h L

end
end Voronoi.EqualBoxes
