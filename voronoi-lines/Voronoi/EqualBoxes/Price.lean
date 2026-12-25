import Voronoi.EqualBoxes.Apply

/-!
# Reduction to rapidly increasing assigned diameters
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

/-- The gap and the exposure may be fixed first. The remaining test
can then depend on the bound for repeated partner labels. -/
theorem price (D₀ : DiameterRows.Scheme d) (a : 0 < η) (b : η ≤ 1) (g : 1 ≤ G) :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ}, Rate .height 0 x → Rate .height 1 y →
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d))
      (w : Finset S.label → ℝ), Tall D₀ S → Protected S w η →
      (∀ i ∈ S.M, S.d i ≤ w i) →
      ShortTest S w (Budget.levels S.n) L (x (Budget.levels S.n)) (y (Budget.levels S.n)) G →
      S.M.card ≤ (support S.M).card * f (Budget.levels S.n) := by
  obtain ⟨L,h⟩ := paid D₀
  refine ⟨L,?_⟩
  intro x y u v
  obtain ⟨K,_,m,n,r,s,t⟩ := RadialKeys.estimate d L a b g u v
  obtain ⟨f,l,c⟩ := h (G:=K) r s
  refine ⟨f,l,?_⟩
  intro S w high law big test
  obtain ⟨_,key,q⟩ := t _ S w big test
  exact c S key high law q

end
end Voronoi.EqualBoxes
