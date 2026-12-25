import Voronoi.PathCharts.Patches

/-!
# Fixing the color of the distant contact
-/

namespace Voronoi.ShortRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Tier Soft
open scoped Classical
noncomputable section

variable {d n m b h L J k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {a t a₀ t₀ : Finset S.label → ℝ} {D₀ : S.label → Prop}
variable {χ : Option ℕ}

theorem selected (t : Threshold D K B) (cap : 1000000000*(factor (2*K))^2*η ≤ 1)
    (h : Guard.Bound (χ:=some d) (Patches (2*K) η B) (Rate .height 1)) :
    Guard.Bound (χ:=some d) (Selected D η) (Rate .height 1) := by
  refine BandCost.layers h (Rate.const 4) ?_
  intro S s
  haveI : Nonempty S.label := Fintype.card_pos_iff.mp S.positive
  choose! x y z b using fun i m => (s i m).2
  let c := S.color ∘ z
  refine ⟨_,c,(card_le_univ _).trans ?_,?_⟩
  · rw [Fintype.card_fin]; exact Nat.add_le_add_right S.small 2
  intro i _
  have sub : (S.piece c i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine Soft.build (D₀:=Clusters.Away S (z i)) t cap (fun _ m => (s _ (sub m)).1) ?_
  intro j l
  refine ⟨_,_,_,(b _ (sub l)).sub sub l,?_⟩
  funext u
  change (S.color u ≠ c j) = (S.color u ≠ c i)
  rw [(mem_fiber.mp l).2]

end
end Voronoi.ShortRows
