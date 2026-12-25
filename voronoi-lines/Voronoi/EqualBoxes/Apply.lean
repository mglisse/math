import Voronoi.EqualBoxes.Bits

/-!
# Joining the spatial and normal positions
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

abbrev Space := (R3 × ℝ) × (ℝ × R3)

theorem position_of (key : Keys S w η B p) (v : Tall D₀ S) (law : Protected S w η)
    (test : Test S.M p h L n J G) :
    Realizes S.M (Guard.band S) Space h L (length D₀+n)
      (DiameterRows.cost D₀ L+J) (gap D₀ G) := by
  have g : G ≤ gap D₀ G := le_max_right ..
  have r : 0 < length D₀ := Nat.add_pos_right _ (by decide)
  exact Test.refine (test.gap g) (gap_large D₀ G).le r
    (fun I _ => inside key v law I h L G)

variable {x y : ℕ → ℕ}

theorem paid (D₀ : DiameterRows.Scheme d) :
    ∃ L : ℕ, ∀ {x y : ℕ → ℕ} {G : ℝ}, Rate .height 0 x → Rate .height 1 y →
    ∃ f : ℕ → ℕ, Rate .height 1 f ∧ ∀ (S : Sample R3 (some d))
      {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {η B : ℝ},
      Keys S w η B p → Tall D₀ S → Protected S w η →
      Test S.M p (Budget.levels S.n) L (x (Budget.levels S.n)) (y (Budget.levels S.n)) G →
      S.M.card ≤ (support S.M).card * f (Budget.levels S.n) := by
  obtain ⟨L,h⟩ := LocalMount.price d Space
  refine ⟨L,?_⟩
  intro x y G u v
  obtain ⟨f,r,t⟩ := h (gap_large D₀ G).le ((Rate.const (length D₀)).add u)
    ((Rate.const (DiameterRows.cost D₀ L)).add v)
  exact ⟨f,r,fun S _ _ _ _ k₀ a b z => t S (position_of k₀ a b z)⟩

end
end Voronoi.EqualBoxes
