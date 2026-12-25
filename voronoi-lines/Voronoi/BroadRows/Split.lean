import Voronoi.BroadRows.Orient

/-!
# Separating the transverse pairs
-/

namespace Voronoi.BroadRows

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth Bundle
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {a A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}
variable {χ : Option ℕ}

theorem split (pc : 0 < c)
    (low : Guard.Bound (χ:=χ) (Cap τ c) (Rate .height 1)) :
    Guard.Bound (χ:=χ) (fun S => Spread S τ) (Rate .height 1) := by
  let κ := c/4
  have k : 0 < κ := by unfold κ; positivity
  refine BandCost.pair low (TransverseRows.samples χ (by positivity : 0 < 4/(κ^2/2))) ?_
  intro S f
  let y := fun i : Finset S.label =>
    decide (∀ x ∈ i, ∀ z ∈ i, gap (S.L x).u (S.L z).u ≤ κ)
  refine ⟨y,?_⟩
  intro i _
  by_cases e : y i = true
  · exact .inl ⟨fun _ m => f _ (mem_fiber.mp m).1,
      fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e)⟩
  right
  intro j w
  have l : ¬∀ x ∈ j, ∀ z ∈ j, gap (S.L x).u (S.L z).u ≤ κ :=
    fun r => e ((mem_fiber.mp w).2.symm.trans (decide_eq_true r))
  push Not at l
  obtain ⟨x,g,z,l,r⟩ := l
  have s := pow_le_pow_left₀ k.le r.le 2
  rw [gap_sq (S.L x).unit (S.L z).unit] at s
  have w : |inner ℝ (S.L x).u (S.L z).u| ≤ 1-κ^2/2 := by linarith only [s]
  exact ⟨x,g,z,l,Transverse.across (by positivity) (S.L x).unit (S.L z).unit w⟩

end
end Voronoi.BroadRows
