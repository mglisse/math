import Voronoi.DiameterBoxes.Caps
import Voronoi.BandCost.Radii

/-!
# A diameter band in arbitrary units and arbitrary positions
-/

namespace Voronoi.DiameterBand

open Finset Exponent Exponent.Count Nearest Budget ContactOrder Tier Towers
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {f g : ℕ → ℕ} {b k d n h : ℕ} {R K D H : ℝ}

def unitBand (S : Sample R3 χ) := ∀ i ∈ S.M, S.d i ∈ Set.Icc (1:ℝ) 2

theorem normalized (d : ℕ) :
    Guard.Bound (χ:=some d) unitBand (Rate .height 1) := by
  obtain ⟨H,h,v⟩ := DiameterBoxes.high d
  refine BandCost.pair v (BandCost.low (some d) h) ?_
  intro S u
  let k := fun i => decide (H ≤ S.r i)
  refine ⟨k,?_⟩
  intro i _
  by_cases z : k i = true
  · left
    intro j m
    obtain ⟨l,e⟩ := mem_fiber.mp m
    exact ⟨u _ l,of_decide_eq_true (e.trans z)⟩
  right
  intro j m
  obtain ⟨l,e⟩ := mem_fiber.mp m
  have low : ¬ H ≤ S.r j := fun b => z (e.symm.trans (decide_eq_true b))
  exact ⟨(u _ l).1,(lt_of_not_ge low).le⟩

theorem samples (χ : Option ℕ) :
    Guard.Bound (χ:=χ) (fun S => OneBand S.M S.d) (Rate .height 1) := by
  have a : Guard.Bound (χ:=χ) unitBand (Rate .height 1) := by
    cases χ with
    | none =>
      obtain ⟨f,v,c⟩ := normalized 0
      exact ⟨f,v,fun S h => c (recorded S) h⟩
    | some d => exact normalized d
  obtain ⟨f,v,c⟩ := a
  refine ⟨f,v,?_⟩
  rintro S ⟨D,p,w⟩
  apply c (S.scaled p)
  intro i hi
  rw [S.scaled_d]
  exact ⟨(one_le_div p).mpr (w _ hi).1,(div_le_iff₀ p).mpr (w _ hi).2⟩

end
end Voronoi.DiameterBand
