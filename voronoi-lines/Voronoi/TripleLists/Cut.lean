import Voronoi.GateLists.Input
import Voronoi.LengthRows.Count
import Voronoi.PowerRows.Gaps
import Voronoi.ShortRows.Combine

/-!
# Removing the previously bounded cases
-/

namespace Voronoi.TripleLists

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths ShortPairs Needle Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ}
variable {d n b h k : ℕ} {J K η δ H G c A ε : ℝ}
variable {p : Plot.Parameters (some d)}

theorem cut {Q R U : Sample R3 χ → Prop} (x : Guard.Bound (χ:=χ) R (Rate .height 1)) (y : Guard.Bound (χ:=χ) U (Rate .height 1))
    (law : ∀ S, Q S → ∃ g : Finset S.label → Prop,
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, ¬ g i) → R (S.within I j)) ∧
      (∀ I, ∀ j : I ⊆ S.M, (∀ i ∈ I, g i) → U (S.within I j))) : Guard.Bound (χ:=χ) Q (Rate .height 1) := by
  obtain ⟨f,a,p⟩ := x
  obtain ⟨t,b,q⟩ := y
  refine ⟨_,(Rate.const 2).mul (a.add b),Guard.Pays.layers
    (Guard.Pays.either (f:=f) (g:=t) p q) (fun _ => 2) ?_⟩
  intro S u
  obtain ⟨g,f,h⟩ := law S u
  let k (i) := decide (g i)
  refine ⟨Bool,k,(card_le_univ _).trans (by decide : Fintype.card Bool ≤ 2),?_⟩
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

theorem lengths (n : ℕ) : Guard.Bound (χ:=χ) (Lengths.Rule n) (Rate .height 1) := by
  obtain ⟨f,s,y⟩ := LengthRows.count χ
  exact ⟨_,(Tier.Rate.const (Lengths.fee n)).mul s,fun S h => y S _ ⟨n,rfl,h⟩⟩

theorem gaps (b : 1 ≤ n) : Guard.Bound (χ:=χ) (Tilted.Rule n) (Rate .height 1) := by
  obtain ⟨f,s,y⟩ := PowerRows.gaps χ
  exact ⟨_,(Tier.Rate.const (Tilted.fee n)).mul s,fun S h => y S _ ⟨n,b,rfl,h⟩⟩

end
end Voronoi.TripleLists
