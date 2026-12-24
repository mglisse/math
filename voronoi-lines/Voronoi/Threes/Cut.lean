import Voronoi.Extents.Count
import Voronoi.Needle.Split

/-!
# A binary split preserving the cost class
-/

namespace Voronoi.Threes

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
attribute [local instance] Exposure.geometry
open Transverse ContactOrder Breadth Paths
variable {ε : ℝ} {D : ℕ}
open ShortPairs Needle

theorem cut {Q R U : Sample R3 χ → Prop} (x : Guard.Bound (χ:=χ) R (Tier.Rate .height 2)) (y : Guard.Bound (χ:=χ) U (Tier.Rate .height 2))
    (law : ∀ S, Q S → ∃ g : Finset S.label → Prop,
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, ¬ g i) → R (S.within I j)) ∧
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, g i) → U (S.within I j))) : Guard.Bound (χ:=χ) Q (Tier.Rate .height 2) := by
  refine (x.either y).partition 2 ?_
  intro S u
  obtain ⟨g,f,h⟩ := law S u
  let k (i) := decide (g i)
  refine ⟨Bool,k,(card_le_univ _).trans (by decide),?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · right
    apply h _ sub
    intro l m
    exact of_decide_eq_true ((mem_fiber.mp m).2.trans z)
  left
  apply f _ sub
  intro l m t
  exact z ((mem_fiber.mp m).2.symm.trans (decide_eq_true t))

end
end Voronoi.Threes
