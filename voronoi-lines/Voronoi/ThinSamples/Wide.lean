import Voronoi.ThinSamples.Directions

/-!
# Disposing of broad observations
-/

namespace Voronoi.ThinSamples

open Finset Exponent Exponent.Count Exponent.Nearest Tier Budget Orders Short Transverse ContactOrder Breadth Paths
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H K M R c ε η δ ξ z : ℝ} {N : R3}
variable {P : Sample R3 (some d) → Prop} {D₀ : DiameterRows.Scheme d}
variable {a t : Finset S.label → ℝ}

theorem wide (pc : 0 < c) (her : NamedPrice.Hereditary P)
    (lo : Guard.Bound (fun S => P S ∧ Narrow c S) (Rate .height 1)) :
    Guard.Bound P (Rate .height 1) := by
  have hi := BroadRows.samples (some d) (show 0 < c/64 from div_pos pc (by norm_num))
  refine BandCost.pair lo hi ?_
  intro S w
  obtain ⟨u,e⟩ := Precision.widths S
  obtain ⟨a,m,_⟩ := Paths.measurements (S:=S) (d₀:=S.d) (h₀:=u) (fun _ f => ⟨rfl,e _ f⟩)
  let k := fun i => decide (64*a i ≤ c)
  refine ⟨k,?_⟩
  intro i _
  have sub : (S.piece k i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  by_cases z : k i = true
  · left
    exact ⟨her _ w _ sub,a,_,m.sub sub,fun _ h =>
      of_decide_eq_true ((mem_fiber.mp h).2.trans z)⟩
  right
  intro j u
  have m₀ : ¬64*a j ≤ c := fun x => z ((mem_fiber.mp u).2.symm.trans (decide_eq_true x))
  obtain ⟨x,r,y,q,d⟩ := (m.band _ (sub u)).1
  refine ⟨x,r,y,q,le_trans ?_ d⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [m₀]) (S.positive_d _ (sub u)).le

end
end Voronoi.ThinSamples
